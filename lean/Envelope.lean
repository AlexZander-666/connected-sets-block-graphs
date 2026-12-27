import Base
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Integer bounds for a rooted profile

The domain parameters are d extra vertices above one per block, k blocks beyond the first.
The nonnegative integer w is the external root weight minus one.
-/

namespace Block20

def tri : ℕ → ℕ
  | 0 => 0
  | k + 1 => tri k + k

theorem tri_add (k l : ℕ) : tri (k + l) = tri k + tri l + k*l := by
  induction l with
  | zero => simp [tri]
  | succ l ih => rw [← Nat.add_assoc, tri, tri, ih]; ring

theorem tri_merge (k l : ℕ) :
    tri (k + l + 1) = tri k + tri l + (k + l + k*l) := by
  rw [tri, tri_add]; ring

def floorH (d k : ℕ) := 2 * 2^d + k
def peakH (d k : ℕ) := 2^(d + k + 1)
def cap (d k : ℕ) := peakH d k + floorH d k
def cutCost (w i j : ℕ) := (w+2)*2^i + 2*2^j
def Admissible (d w m : ℕ) := ∀ i j : ℕ, i+j=d → m ≤ cutCost w i j
def roof (d k w m : ℕ) := (w+2)*(2*2^d) + k*m + tri k
def Low (d k n h : ℕ) :=
  ∀ w m : ℕ, Admissible d w m → roof d k w m ≤ n + (k+1) + w*h

theorem dpos (d : ℕ) : 1 ≤ 2^d := Nat.one_le_pow d 2 (by decide)
theorem flor (d k : ℕ) : 2 ≤ floorH d k := by
  unfold floorH
  have := dpos d
  omega

theorem peak_mul (i j k l : ℕ) :
    peakH (i+j) (k+l+1) = peakH i k * peakH j l := by
  unfold peakH
  rw [← pow_add, show i + j + (k + l + 1) + 1 = i + k + 1 + (j + l + 1) by omega]

theorem adm_shift {i j w m w' : ℕ} (h : Admissible (i+j) w m)
    (e : w'+2 = (w+2)*2^j) : Admissible i w' m :=
  fun a b hab ↦ by
    have hm := h (a+j) b (by omega)
    simpa only [cutCost, e, pow_add, mul_assoc, mul_left_comm, mul_comm] using hm

theorem adm_flip {i j w m : ℕ} (h : Admissible (i+j) w m) : Admissible (j+i) w m :=
  (Nat.add_comm i j) ▸ h

/-- The separating contribution to h after removing its two principal factors. -/
def pivot (i j u v : ℕ) := 2*(2^i * 2^j) + 2^i + 2^j*u + 2^i*v

/-- Product at a cut root gives strictly more than the auxiliary lower term. -/
theorem root_strict (i j u v : ℕ) :
    pivot i j u v < (2*2^i+u)*(2*2^j+v) := by
  have di := dpos i
  have dj := dpos j
  unfold pivot
  nlinarith [Nat.mul_le_mul_left (2^i) dj]

theorem twin_slack {i j u v h : ℕ}
    (e : 2*h = (2*2^i+u)*(1+(2*2^j+v))) :
    2*h = 2*pivot i j u v + u*(1+v) := by
  rw [e]; unfold pivot; ring


theorem pivot_base {i j u v k l : ℕ} (ku : k ≤ u) (lv : l ≤ v) :
    floorH (i+j) (k+l+1) ≤ pivot i j u v ∧
    (pivot i j u v = floorH (i+j) (k+l+1) → i = 0 ∧ u = k ∧ v = l) := by
  have di := dpos i
  have dj := dpos j
  have hu : u ≤ 2^j*u := by simpa using Nat.mul_le_mul_right u dj
  have hv : v ≤ 2^i*v := by simpa using Nat.mul_le_mul_right v di
  unfold floorH pivot
  rw [pow_add]
  refine ⟨by omega, fun e ↦ ⟨?_,by omega,by omega⟩⟩
  have hi : 2^i = 1 := by omega
  cases i with
  | zero => rfl
  | succ n => rw [pow_succ] at hi; omega

theorem shift_exists (w j : ℕ) : ∃ t, t+2=(w+2)*2^j :=
  ⟨(w+2)*2^j-2, Nat.sub_add_cancel
    ((Nat.le_add_left 2 w).trans (by simpa using Nat.mul_le_mul_left (w+2) (dpos j)))⟩

/-- Exact cancellation, written using only natural-number addition on both sides. -/
theorem lower_identity (i j k l u v w m : ℕ) :
    roof (i+j) (k+l+1) w m + (2*2^i+u) + (2*2^j+v)
      + cutCost w i j + (u + v + u*v)
      + (k+1) + (l+1)
      + ((w+2)*2^j)*(2*2^i+u) + ((w+2)*2^i)*(2*2^j+v)
      =
    ((w+2)*2^j)*(2*2^i) + k*m + tri k +
    (((w+2)*2^i)*(2*2^j) + l*m + tri l)
      + m + (k+l+k*l)
      + (2*2^i+u)*(2*2^j+v) + (k+l+1+1) + w*pivot i j u v
      + 2*(2*2^i+u) + 2*(2*2^j+v) := by
  unfold roof pivot cutCost
  rw [pow_add, tri_merge]
  ring


theorem lower_combine {i j k l u v n₁ n₂ n h w m : ℕ}
    (ku : k ≤ u) (lv : l ≤ v)
    (a : Low i k n₁ (2*2^i+u)) (b : Low j l n₂ (2*2^j+v))
    (num : n + (2*2^i+u) + (2*2^j+v) = n₁+n₂+(2*2^i+u)*(2*2^j+v))
    (ph : pivot i j u v ≤ h) (am : Admissible (i+j) w m) :
    roof (i+j) (k+l+1) w m ≤ n+(k+l+1+1)+w*h ∧
    (n+(k+l+1+1)+w*h = roof (i+j) (k+l+1) w m →
      u=k ∧ v=l ∧ cutCost w i j = m ∧ w*h = w*pivot i j u v) := by
  obtain ⟨p,hp⟩ := shift_exists w j
  obtain ⟨q,hq⟩ := shift_exists w i
  have a1 := a p m (adm_shift am hp)
  have b1 := b q m (adm_shift (adm_flip am) hq)
  unfold roof at a1 b1
  rw [hp] at a1
  rw [hq] at b1
  have mc := am i j rfl
  have uv := Nat.mul_le_mul ku lv
  have hw := Nat.mul_le_mul_left w ph
  have eq := lower_identity i j k l u v w m
  rw [← hp, ← hq, Nat.add_mul p 2 (2*2^i+u), Nat.add_mul q 2 (2*2^j+v),
    hp, hq] at eq
  omega

end Block20
