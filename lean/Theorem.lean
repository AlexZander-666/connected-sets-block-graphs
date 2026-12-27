import Unique

/-! # The extremal theorem with the problem's original parameters n and b -/
namespace Block20

open Finset
variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {G : Graph α} {F : Graph β} {s : Finset α} {t : Finset β} {n b d k : ℕ}

def minValue (n b : ℕ) : ℕ :=
  let d := n-1-b
  4*2^d + 2*(b-1)*(2^(d/2)+2^((d+1)/2)) + (b-1)*(b-2)/2 - b

def maxValue (n b : ℕ) : ℕ := 2^(n-1) + 2^(n-b) + b - 2

theorem tri_twice (k : ℕ) : 2*tri k=k*(k-1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tri,Nat.add_sub_cancel]
    cases k with
    | zero => rfl
    | succ k =>
      rw [Nat.add_sub_cancel] at ih
      nlinarith

theorem decode_low (n b d k : ℕ) (hn : n=d+k+2) (hb : b=k+1) :
    minValue n b + (k+1) = roof d k 0 (mid d) := by
  have eq : (b-1)*(b-2)/2 = tri k := by
    rw [hb,Nat.add_sub_cancel,show k+1-2=k-1 by omega,← tri_twice]; omega
  unfold minValue
  rw [show n-1-b=d by omega]
  dsimp only
  rw [eq,hb,Nat.add_sub_cancel]
  have v : 1 ≤ 2^(d/2) + 2^((d+1)/2) :=
    (dpos _).trans (Nat.le_add_right _ _)
  have u : k ≤ 2*k*(2^(d/2)+2^((d+1)/2)) :=
    (show k ≤ 2*k by omega).trans (by simpa using Nat.mul_le_mul_left (2*k) v)
  rw [Nat.sub_add_cancel (by have := dpos d; omega)]
  unfold roof mid cutCost
  ring

theorem decode_high (n b d k : ℕ) (hn : n=d+k+2) (hb : b=k+1) :
    maxValue n b + 1 = cap d k := by
  unfold maxValue cap peakH floorH
  rw [show n-1=d+k+1 by omega, show n-b=d+1 by omega,pow_succ 2 d]
  have := dpos d
  have := dpos (d+k+1)
  have := dpos (d+k)
  omega

/-- All inputs are finite simple connected graphs whose maximal blocks are cliques. -/
def Domain (G : Graph α) (s : Finset α) (n b : ℕ) : Prop :=
  s.card=n ∧ 2 ≤ n ∧ Good G s ∧ count G s=b

theorem Domain.valid (h : Domain G s n b) : 2 ≤ n ∧ 1 ≤ b ∧ b ≤ n-1 := by
  obtain ⟨rfl,hn,hs,rfl⟩ := h
  exact ⟨hn,hs.domain hn⟩

theorem Domain.extremes (h : Domain G s n b) :
    minValue n b ≤ N G s ∧ N G s ≤ maxValue n b ∧
    (N G s = minValue n b ↔ Minimum G s (n-1-b) (b-1)) ∧
    (N G s = maxValue n b ↔ Maximum G s (n-1-b) (b-1)) := by
  have ⟨_,_,_⟩ := h.valid
  obtain ⟨sz,_,hs,bc⟩ := h
  have hn : n=n-1-b+(b-1)+2 := by omega
  have hb : b=b-1+1 := by omega
  have low := decode_low _ _ _ _ hn hb
  have high := decode_high _ _ _ _ hn hb
  have bounds := hs.bounds (sz.trans hn) (bc.trans hb)
  exact ⟨by omega,by omega,
    Iff.trans (by omega) (hs.minimum_iff (sz.trans hn) (bc.trans hb)),
    Iff.trans (by omega) (hs.maximum_iff (sz.trans hn) (bc.trans hb))⟩


theorem realizable (sn : s.card=n) (hn : 2 ≤ n) (hb : 1 ≤ b) (le : b ≤ n-1) :
    (∃ G, Domain G s n b ∧ N G s=minValue n b) ∧
    (∃ G, Domain G s n b ∧ N G s=maxValue n b) := by
  have eqn : n=n-1-b+(b-1)+2 := by omega
  have eqb : b=b-1+1 := by omega
  obtain ⟨⟨A,ga,ba,na⟩,⟨B,gb,bb,nb⟩⟩ := attained (sn.trans eqn)
  have low := decode_low _ _ _ _ eqn eqb
  have high := decode_high _ _ _ _ eqn eqb
  exact ⟨⟨A,⟨sn,hn,ga,ba.trans eqb.symm⟩,by omega⟩,
    ⟨B,⟨sn,hn,gb,bb.trans eqb.symm⟩,by omega⟩⟩

theorem feasible (sn : s.card=n) :
    (∃ G, Domain G s n b) ↔ 2 ≤ n ∧ 1 ≤ b ∧ b ≤ n-1 :=
  ⟨fun h ↦ h.elim fun _ p ↦ p.valid,
    fun h ↦ (realizable sn h.1 h.2.1 h.2.2).1.elim fun g p ↦ ⟨g,p.1⟩⟩

theorem unique_min (a : Domain G s n b) (p : Domain F t n b)
    (x : N G s=minValue n b) (y : N F t=minValue n b) : Iso G s F t :=
  ((a.extremes.2.2.1).mp x).unique ((p.extremes.2.2.1).mp y)

theorem unique_max (a : Domain G s n b) (p : Domain F t n b)
    (x : N G s=maxValue n b) (y : N F t=maxValue n b) : Iso G s F t :=
  ((a.extremes.2.2.2).mp x).unique ((p.extremes.2.2.2).mp y)

end Block20
