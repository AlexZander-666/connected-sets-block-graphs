import Theorem
import Mathlib.Data.Real.Basic

/-! # Affine envelopes on the entire safe domain, over real weights

Write x = 1+w. The auxiliary cost is explicit and the comparison is lossless
even at the switch points. The unrooted result Theorem.lean does not rely on real arithmetic.
-/

namespace Block20
open Finset
noncomputable section

def price (w : ℝ) (i j : ℕ) := (w+2)*2^i + 2*2^j
def validCost (d : ℕ) (w m : ℝ) := ∀ i j : ℕ, i+j=d → m ≤ price w i j
def budget (d k : ℕ) (w m : ℝ) :=
  (w+2)*(2*2^d) + (k:ℝ)*m + (tri k:ℝ)
def gap (d k n h : ℕ) (w m : ℝ) :=
  (n:ℝ) + (k+1:ℝ) + w*h - budget d k w m
def shift (w : ℝ) (j : ℕ) := (w+2)*2^j - 2
def crossTerm (u v : ℕ) : ℕ := u+v+u*v

variable {d i j k l h u v n₁ n₂ n : ℕ} {w m : ℝ}

theorem shift_nonneg (hw : 0 ≤ w) (j : ℕ) : 0 ≤ shift w j := by
  have p : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  unfold shift
  nlinarith

theorem validCost.shift_left (hm : validCost (i+j) w m) :
    validCost i (shift w j) m := by
  intro x y eq
  have t := hm (x+j) y (by omega)
  unfold price shift
  unfold price at t
  rw [pow_add] at t
  linarith

theorem validCost.shift_right (hm : validCost (i+j) w m) :
    validCost j (shift w i) m :=
  validCost.shift_left (i:=j) (j:=i) (by rw [Nat.add_comm]; exact hm)

theorem cross_le (uk : k ≤ u) (vl : l ≤ v) :
    crossTerm k l ≤ crossTerm u v ∧ (crossTerm k l=crossTerm u v → u=k ∧ v=l) := by
  have := Nat.mul_le_mul uk vl
  unfold crossTerm
  omega

theorem gap_formula (h₁ h₂ : ℕ) (hw mw : ℝ)
    (e₁ : h₁=2*2^i+u) (e₂ : h₂=2*2^j+v)
    (counted : n+h₁+h₂=n₁+n₂+h₁*h₂) :
    gap (i+j) (k+l+1) n h hw mw =
      gap i k n₁ h₁ (shift hw j) mw + gap j l n₂ h₂ (shift hw i) mw
       + (price hw i j - mw)
       + ((crossTerm u v:ℝ) - (crossTerm k l:ℝ))
       + hw * ((h:ℝ) - (pivot i j u v:ℝ)) := by
  have e : (n:ℝ)+h₁+h₂=(n₁:ℝ)+n₂+(h₁:ℝ)*h₂ := by exact_mod_cast counted
  rw [e₁,e₂] at e ⊢
  unfold gap budget price shift crossTerm pivot
  rw [tri_merge, pow_add]
  push_cast at e ⊢
  linear_combination e


theorem gap_parts {h₁ h₂ : ℕ} (hw : 0 ≤ w) (hm : validCost (i+j) w m)
    (e₁ : h₁=2*2^i+u) (e₂ : h₂=2*2^j+v)
    (counted : n+h₁+h₂=n₁+n₂+h₁*h₂)
    (hu : k ≤ u) (hv : l ≤ v) (ph : pivot i j u v ≤ h)
    (a : 0 ≤ gap i k n₁ h₁ (shift w j) m) (b : 0 ≤ gap j l n₂ h₂ (shift w i) m) :
    0 ≤ gap (i+j) (k+l+1) n h w m ∧
    (0 < w → gap (i+j) (k+l+1) n h w m = 0 →
      h = pivot i j u v ∧ u=k ∧ v=l ∧ price w i j=m) := by
  have cost := sub_nonneg.mpr (hm i j rfl)
  have sum := cross_le hu hv
  have delta : (crossTerm k l:ℝ) ≤ (crossTerm u v:ℝ) := by exact_mod_cast sum.1
  have diff := sub_nonneg.mpr delta
  have sep : (pivot i j u v:ℝ) ≤ (h:ℝ) := by exact_mod_cast ph
  have extra := mul_nonneg hw (sub_nonneg.mpr sep)
  rw [gap_formula (h:=h) (k:=k) (l:=l) h₁ h₂ w m e₁ e₂ counted]
  refine ⟨by linarith only [a,b,cost,diff,extra],fun pos zero ↦ ?_⟩
  have de : (crossTerm k l:ℝ) = (crossTerm u v:ℝ) := by
    linarith only [a,b,cost,diff,extra,zero]
  have z : w*((h:ℝ)-(pivot i j u v:ℝ))=0 := by
    linarith only [a,b,cost,diff,extra,zero]
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left pos.ne')
  have ⟨ku,lv⟩ := sum.2 (by exact_mod_cast de)
  exact ⟨by exact_mod_cast eq,ku,lv,by linarith only [a,b,cost,diff,extra,zero]⟩

variable {α : Type} [DecidableEq α] {G : Graph α} {s a b : Finset α} {r c : α}

/-- At a positive weight increment, the chosen root is a private vertex in the first clique. -/
def Oriented (G : Graph α) (s : Finset α) (r : α) (i j l : ℕ) : Prop :=
  ∃ c a b, Split G s c a b ∧ Complete G a ∧ a.card=i+2 ∧ r ∈ a ∧ r ≠ c ∧ Tail G b c j l

def BestRoot (G : Graph α) (s : Finset α) (r : α) (d k : ℕ) (w m : ℝ) : Prop :=
  (k=0 ∧ Complete G s ∧ r ∈ s ∧ s.card=d+2) ∨
  ∃ i j l, d=i+j ∧ k=l+1 ∧ Oriented G s r i j l ∧ price w i j=m


theorem clique_gap (cl : Complete G s) (rs : r ∈ s) (sz : s.card=d+2) (w m : ℝ) :
    gap d 0 (N G s) (H G s r) w m = 0 := by
  have h := cl.hit rs
  have n := cl.num
  rw [sz,show d+2-1=d+1 by omega,pow_succ] at h
  rw [sz,pow_succ,pow_succ] at n
  have t : (N G s:ℝ)+1=(2:ℝ)^d*2*2 := by exact_mod_cast n
  unfold gap budget
  rw [h,tri]
  push_cast
  linear_combination t

theorem Good.all_weights {s : Finset α} {r : α} {d k : ℕ} {w m : ℝ}
    (hs : Good G s) (rs : r ∈ s) (p : Profile G s r d k)
    (hw : 0 ≤ w) (hm : validCost d w m) :
    0 ≤ gap d k (N G s) (H G s r) w m ∧
    (0 < w → gap d k (N G s) (H G s r) w m = 0 → BestRoot G s r d k w m) := by
  have sz := p.size
  have bc := p.blocks
  have big : 2 ≤ s.card := by omega
  by_cases cl : Complete G s
  · have := cl.single big
    have k0 : k=0 := by omega
    subst k
    rw [clique_gap cl rs sz]
    exact ⟨le_rfl,fun _ _ ↦ .inl ⟨rfl,cl,rs,sz⟩⟩
  obtain ⟨c,a,b,z,rt⟩ := hs.root_split big cl rs
  obtain ⟨i,k₁,A⟩ := (z.left_good hs).profiles z.left z.ca
  obtain ⟨j,k₂,B⟩ := (z.flip.left_good hs).profiles z.right z.cb
  have ⟨n₀,m₀⟩ := z.domain A B
  have eqd : d=i+j := by omega
  have eqk : k=k₁+k₂+1 := by omega
  rw [eqd] at hm
  rw [eqd,eqk]
  have aa := (Good.all_weights (z.left_good hs) z.ca A
    (shift_nonneg hw j) hm.shift_left).1
  have bb := (Good.all_weights (z.flip.left_good hs) z.cb B
    (shift_nonneg hw i) hm.shift_right).1
  obtain ⟨u,ku,eu⟩ := A.excess
  obtain ⟨v,lv,ev⟩ := B.excess
  have strict (e : r=c) : pivot i j u v < H G s r := by
    rw [e,z.hit,eu,ev]
    exact root_strict i j u v
  have eq (tw : Twins G a r c) : 2 * H G s r = 2 * pivot i j u v + u*(1+v) :=
    twin_slack (by rw [z.twin_hit tw,eu,ev])
  have ph : pivot i j u v ≤ H G s r :=
    rt.elim (fun e ↦ (strict e).le) (fun tw ↦ by have := eq tw; omega)
  have result := gap_parts hw hm eu ev z.num ku lv ph aa bb
  refine ⟨result.1,fun pos zero ↦ .inr ?_⟩
  obtain ⟨sharp,uk,vl,cost⟩ := result.2 pos zero
  have tw := rt.resolve_left (fun e ↦ (strict e).ne sharp.symm)
  have delta := eq tw
  rw [sharp] at delta
  have hu : u=0 := (mul_eq_zero.mp (by omega : u*(1+v)=0)).resolve_right (by omega)
  have one := A.blocks
  have na := A.size
  have ha := (z.left_good hs).of_count_one z.left (by omega)
  have tb := B.rigid (by rw [ev,vl]; rfl)
  exact ⟨i,j,k₂,rfl,by omega,⟨c,a,b,z,ha,by omega,tw.1,tw.2.2.1,tb⟩,cost⟩
termination_by s.card
decreasing_by
  · exact z.lt
  · exact z.flip.lt


omit [DecidableEq α] in
theorem Oriented.ends (h : Oriented G s r i j l) : Ends G s i j l := by
  obtain ⟨c,a,b,z,cl,sz,_,_,tb⟩ := h
  exact ⟨c,a,b,z,cl,sz,tb⟩

theorem Oriented.hit (h : Oriented G s r i j l) :
    H G s r = 2*2^(i+j) + (l+1)*2^i := by
  obtain ⟨c,a,b,z,cl,sz,ra,rc,tb⟩ := h
  have ht := z.twin_hit (cl.twins ra z.ca rc)
  have hb := tb.spec.2.2.2.2.1
  rw [cl.hit z.ca,sz,show i+2-1=i+1 by omega,pow_succ,hb] at ht
  unfold floorH at ht
  rw [pow_add]
  nlinarith

theorem Oriented.gap_zero (h : Oriented G s r i j l) (w : ℝ) :
    gap (i+j) (l+1) (N G s) (H G s r) w (price w i j)=0 := by
  have n := h.ends.spec.2.2.2
  have e := congrArg (Nat.cast : ℕ → ℝ) n
  unfold roof cutCost at e
  unfold gap budget price
  rw [h.hit]
  push_cast at e ⊢
  linear_combination e

theorem BestRoot.zero (b : BestRoot G s r d k w m) :
    gap d k (N G s) (H G s r) w m = 0 := by
  rcases b with ⟨rfl,cl,rs,sz⟩ | ⟨i,j,l,rfl,rfl,ori,rfl⟩
  · exact clique_gap cl rs sz w m
  · exact ori.gap_zero w

theorem Good.lower_weights (hs : Good G s) (rs : r ∈ s) (p : Profile G s r d k)
    (hw : 0 < w) (hm : validCost d w m) :
    0 ≤ gap d k (N G s) (H G s r) w m ∧
    (gap d k (N G s) (H G s r) w m = 0 ↔ BestRoot G s r d k w m) :=
  ⟨(hs.all_weights rs p hw.le hm).1,
    (hs.all_weights rs p hw.le hm).2 hw, BestRoot.zero⟩

def gapUp (d k n h : ℕ) (w : ℝ) :=
  ((cap d k:ℝ) - ((n:ℝ)+1)) + w*((peakH d k:ℝ) - h)

theorem Good.upper_weights (hs : Good G s) (rs : r ∈ s) (p : Profile G s r d k)
    (hw : 0 < w) :
    0 ≤ gapUp d k (N G s) (H G s r) w ∧
    (gapUp d k (N G s) (H G s r) w = 0 ↔ Fan G s r d k) := by
  have l : (N G s:ℝ)+1 ≤ (cap d k:ℝ) := by exact_mod_cast p.top
  have u : (H G s r:ℝ) ≤ (peakH d k:ℝ) := by exact_mod_cast p.hi
  have mult := mul_nonneg hw.le (sub_nonneg.mpr u)
  unfold gapUp
  refine ⟨add_nonneg (sub_nonneg.mpr l) mult,⟨fun eq ↦ ?_,fun fan ↦ ?_⟩⟩
  · have en : (N G s:ℝ)+1 = (cap d k:ℝ) := by linarith
    have eh : (peakH d k:ℝ) = (H G s r:ℝ) := by
      rw [en,sub_self,zero_add] at eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left hw.ne')
    exact hs.fan_if rs p (by exact_mod_cast en) (by exact_mod_cast eh.symm)
  · have en : (N G s:ℝ)+1 = (cap d k:ℝ) := by exact_mod_cast fan.spec.2.2.2
    rw [en,fan.spec.2.2.1,sub_self,sub_self,mul_zero,zero_add]

end
end Block20
