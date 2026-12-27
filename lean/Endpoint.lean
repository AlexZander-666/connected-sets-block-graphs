import Recover

/-! # The endpoint w=0, the unit and the one-block case -/
namespace Block20
open Finset
noncomputable section

variable {α : Type} [DecidableEq α] {G : Graph α} {s : Finset α} {r : α}
  {d k i j l t : ℕ} {w : ℝ}

theorem price_zero (i j : ℕ) : price 0 i j = (cutCost 0 i j:ℝ) := by
  unfold price cutCost
  push_cast
  rw [zero_add]

theorem valid_mid (d : ℕ) : validCost d 0 (mid d:ℝ) := by
  intro i j e
  rw [price_zero]
  exact_mod_cast mid_adm d i j e

theorem best_zero (size : d < 2^t) : bestCost d 0 t = (mid d:ℝ) := by
  apply le_antisymm
  · have h := best_valid (le_refl (0:ℝ)) size
    have b := h _ _ (halves d).2
    rw [price_zero] at b
    exact b
  · obtain ⟨p,hp⟩ := first_exists (le_refl (0:ℝ)) d
    unfold bestCost line
    rw [hp.locate_eq le_rfl t 0 d (Nat.zero_le _) hp.1 (by simpa)]
    exact valid_mid d _ _ (Nat.add_sub_of_le hp.1)

theorem endpoint (hs : Good G s) (sz : s.card=d+k+2) (bc : count G s=k+1)
    (size : d < 2^t) (r : α) :
    (gap d k (N G s) (H G s r) 0 (bestCost d 0 t)=0 ↔ Minimum G s d k) ∧
    (gapUp d k (N G s) (H G s r) 0=0 ↔ Maximum G s d k) := by
  rw [← hs.minimum_iff sz bc,← hs.maximum_iff sz bc,best_zero size]
  have val : budget d k 0 (mid d:ℝ) = (roof d k 0 (mid d):ℝ) := by
    unfold budget roof
    push_cast
    rw [zero_add]
  unfold gap gapUp
  rw [val,zero_mul,zero_mul,add_zero,add_zero,sub_eq_zero,sub_eq_zero,eq_comm (a:=(cap d k:ℝ))]
  exact ⟨by norm_cast, by norm_cast⟩

theorem one_block (hs : Good G s) (rs : r ∈ s) (sz : s.card=d+2) (bc : count G s=1)
    (w m : ℝ) :
    Complete G s ∧ gap d 0 (N G s) (H G s r) w m=0 ∧
    gapUp d 0 (N G s) (H G s r) w=0 := by
  have cl := hs.of_count_one (by omega) bc
  have fan := (cl.fan rs sz).spec
  have h : (N G s:ℝ)+1=(cap d 0:ℝ) := by exact_mod_cast fan.2.2.2
  exact ⟨cl,clique_gap cl rs sz w m, by
    unfold gapUp
    rw [h,fan.2.2.1,sub_self,sub_self,mul_zero,zero_add]⟩

theorem upper_attained (sz : s.card=d+k+2) (w : ℝ) :
    ∃ G r, r ∈ s ∧ Good G s ∧ count G s=k+1 ∧ Fan G s r d k ∧
      gapUp d k (N G s) (H G s r) w=0 := by
  obtain ⟨G,r,h⟩ := make_max sz
  have t : (N G s:ℝ)+1=(cap d k:ℝ) := by exact_mod_cast h.spec.2.2.2
  exact ⟨G,r,h.center,h.spec.1,h.spec.2.1,h,by
    unfold gapUp
    rw [t,h.spec.2.2.1,sub_self,sub_self,mul_zero,zero_add]⟩

end
end Block20
