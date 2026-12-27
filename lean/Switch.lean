import Weights

/-! # Consecutive differences, isolated ties, and realization -/
namespace Block20
open Finset
noncomputable section

def line (d : ℕ) (w : ℝ) (i : ℕ) := price w i (d-i)
def step (d : ℕ) (w : ℝ) (i : ℕ) := (w+2)*2^i - 2^(d-i)
def First (d : ℕ) (w : ℝ) (p : ℕ) : Prop :=
  p ≤ d ∧ 0 ≤ step d w p ∧ ∀ q < p, step d w q < 0

variable {w : ℝ} {d p q k : ℕ}

theorem step_eq (w : ℝ) (lt : p < d) :
    line d w (p+1) = line d w p + step d w p := by
  unfold line price step
  have eq : 2^(d-p) = (2:ℝ)^(d-(p+1))*2 := by
    conv => lhs; rw [show d-p=d-(p+1)+1 by omega, pow_succ]
  rw [eq,pow_succ]
  ring

theorem step_increases (hw : 0 ≤ w) (lt : p < q) (d : ℕ) :
    step d w p < step d w q := by
  have pos : 0 < w+2 := by linarith
  have l := mul_lt_mul_of_pos_left
    (pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) lt) pos
  have r := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.sub_le_sub_left lt.le d)
  unfold step
  linarith only [l,r]

theorem step_end (hw : 0 ≤ w) (d : ℕ) : 0 < step d w d := by
  have h := one_le_pow₀ (n:=d) (by norm_num : (1:ℝ)≤2)
  unfold step
  rw [Nat.sub_self,pow_zero]
  nlinarith

theorem first_exists (hw : 0 ≤ w) (d : ℕ) : ∃ p, First d w p := by
  have yes : ∃ p, 0 ≤ step d w p := ⟨d,(step_end hw d).le⟩
  exact ⟨Nat.find yes,Nat.find_min' yes (step_end hw d).le,Nat.find_spec yes,
    fun q h ↦ lt_of_not_ge (Nat.find_min yes h)⟩

theorem First.left {q : ℕ} (hp : First d w p) (lt : q < p) : line d w p < line d w q := by
  have diff := hp.2.2 q lt
  have e := step_eq w (lt.trans_le hp.1)
  by_cases h : p = q+1
  · rw [h]
    linarith
  have ig := First.left hp (q:=q+1) (by omega)
  linarith
termination_by p-q
decreasing_by omega


theorem First.right {q : ℕ} (hp : First d w p) (hw : 0 ≤ w) (lt : p < q) (le : q ≤ d) :
    line d w p ≤ line d w q ∧
    (line d w q = line d w p ↔ q=p+1 ∧ step d w p=0) := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [step_eq w (by omega)]
    by_cases h : q=p
    · subst q
      have delta := hp.2.1
      simp only [true_and]
      exact ⟨by linarith,by constructor <;> intro h <;> linarith⟩
    have pq : p < q := by omega
    have inc := hp.2.1.trans_lt (step_increases hw pq d)
    have small := (ih pq (by omega)).1
    exact ⟨by linarith,iff_of_false (by linarith) (by omega)⟩

theorem First.minimizes (hp : First d w p) (hw : 0 ≤ w) :
    validCost d w (line d w p) := by
  intro i j eq
  have h : line d w i = price w i j := by unfold line; rw [show d-i=j by omega]
  rw [← h]
  rcases Nat.lt_trichotomy i p with lt | e | gt
  · exact (hp.left lt).le
  · exact e ▸ le_rfl
  · exact (hp.right hw gt (by omega)).1

theorem First.ties (hp : First d w p) (hw : 0 ≤ w) (le : q ≤ d) :
    line d w q = line d w p ↔ q=p ∨ (q=p+1 ∧ step d w p=0) := by
  rcases Nat.lt_trichotomy q p with lt | e | gt
  · exact iff_of_false (hp.left lt).ne' (by omega)
  · exact iff_of_true (by rw [e]) (Or.inl e)
  · exact (hp.right hw gt le).2.trans (or_iff_right gt.ne').symm

theorem First.has_next (hp : First d w p) (hw : 0 ≤ w) (eq : step d w p=0) :
    p+1 ≤ d :=
  Nat.lt_of_le_of_ne hp.1 (fun e ↦ (step_end hw d).ne' (e ▸ eq))

theorem First.test (hp : First d w p) (hw : 0 ≤ w) (le : q ≤ d) :
    validCost d w (line d w q) ↔ q=p ∨ (q=p+1 ∧ step d w p=0) := by
  rw [← hp.ties hw le]
  have hp' := hp.minimizes hw
  exact ⟨fun h ↦ le_antisymm
    (h p (d-p) (Nat.add_sub_of_le hp.1)) (hp' q (d-q) (Nat.add_sub_of_le le)),
    fun h ↦ h.symm ▸ hp'⟩


/-- One comparison per step. The interval is inclusive, and the first nonnegative
difference remains inside it. The last index d has a strictly positive sentinel. -/
def locate (d : ℕ) (w : ℝ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | t+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      if step d w mid < 0 then locate d w t (mid+1) hi else locate d w t lo mid
    else lo

theorem First.locate_eq (hp : First d w p) (hw : 0 ≤ w)
    (t lo hi : ℕ) (lower : lo ≤ p) (upper : p ≤ hi) (size : hi-lo < 2^t) :
    locate d w t lo hi = p := by
  induction t generalizing lo hi with
  | zero =>
    rw [locate]
    rw [pow_zero] at size
    omega
  | succ t ih =>
    rw [locate]
    split
    · dsimp only
      rw [pow_succ] at size
      split
      · rename_i neg
        have ml : (lo+hi)/2 < p := by
          by_contra ge
          have mp := le_of_not_gt ge
          rcases lt_or_eq_of_le mp with lt | eq
          · exact (not_lt.mpr (hp.2.1.trans (step_increases hw lt d).le)) neg
          · exact (not_lt.mpr (eq ▸ hp.2.1 : 0 ≤ step d w ((lo+hi)/2))) neg
        exact ih _ _ ml upper (by omega)
      · rename_i nonneg
        have pm := le_of_not_gt (fun e ↦ nonneg (hp.2.2 _ e))
        exact ih _ _ lower pm (by omega)
    · omega

def choices (d : ℕ) (w : ℝ) (t : ℕ) : List ℕ :=
  let p := locate d w t 0 d
  if p < d ∧ step d w p=0 then [p,p+1] else [p]

theorem choices_complete {t : ℕ} (size : d < 2^t) (hw : 0 ≤ w) (q : ℕ) :
    q ∈ choices d w t ↔ q ≤ d ∧ validCost d w (line d w q) := by
  obtain ⟨p,hp⟩ := first_exists hw d
  have loc := hp.locate_eq hw t 0 d (Nat.zero_le _) hp.1 (by simpa)
  have bound := hp.1
  unfold choices
  rw [loc]
  by_cases le : q ≤ d
  · rw [hp.test hw le]
    by_cases eq : step d w p=0
    · have n := hp.has_next hw eq
      simp [show p < d by omega,eq,le]
    · simp [eq,le]
  · dsimp only
    split <;> simp <;> omega

theorem choices_size (d t : ℕ) (w : ℝ) :
    1 ≤ (choices d w t).length ∧ (choices d w t).length ≤ 2 := by
  unfold choices
  dsimp only
  split <;> simp

end
end Block20
