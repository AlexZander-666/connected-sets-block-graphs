import Bridge

/-! # Combined statement in the language of finite simple graphs

All outputs are considered up to unrooted isomorphism. The two arguments
of Minimum and Maximum are the excess vertices and the number of blocks minus one.
-/
namespace Block20
open Finset

variable {α β : Type} [DecidableEq α] [DecidableEq β] {s : Finset α} {t : Finset β}
  {n b : ℕ} {g : SimpleGraph α} {f : SimpleGraph β}

omit [DecidableEq β] in
theorem simple_attained (sn : s.card=n) (hn : 2 ≤ n) (hb : 1 ≤ b) (le : b ≤ n-1) :
    (∃ g, Admits g s n b ∧ inducedCount g s=minValue n b) ∧
    (∃ g, Admits g s n b ∧ inducedCount g s=maxValue n b) := by
  obtain ⟨⟨G,h,x⟩,⟨F,p,y⟩⟩ := realizable sn hn hb le
  exact ⟨⟨G.simple,(domain_mathlib G s n b).mp h,(count_induced G s).symm.trans x⟩,
    ⟨F.simple,(domain_mathlib F s n b).mp p,(count_induced F s).symm.trans y⟩⟩

theorem simple_unique (p : Admits g s n b) (q : Admits f t n b)
    (extreme :
      (inducedCount g s=minValue n b ∧ inducedCount f t=minValue n b) ∨
      (inducedCount g s=maxValue n b ∧ inducedCount f t=maxValue n b)) :
    Nonempty (SimpleGraph.Iso (g.induce (↑s : Set α)) (f.induce (↑t : Set β))) := by
  rcases extreme with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
  · exact (((simple_extremes p).2.2.1.mp e₁).unique
      ((simple_extremes q).2.2.1.mp e₂)).mathlib
  · exact (((simple_extremes p).2.2.2.mp e₁).unique
      ((simple_extremes q).2.2.2.mp e₂)).mathlib

omit [DecidableEq β] in
theorem simple_feasible (sn : s.card=n) :
    (∃ g, Admits g s n b) ↔ 2 ≤ n ∧ 1 ≤ b ∧ b ≤ n-1 :=
  ⟨fun h ↦ h.elim fun g p ↦ ((domain_mathlib (fromSimple g) s n b).mpr p).valid,
    fun h ↦ (simple_attained sn h.1 h.2.1 h.2.2).1.elim fun g p ↦ ⟨g,p.1⟩⟩

end Block20
