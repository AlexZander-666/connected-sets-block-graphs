import Profiles

/-! # The minimum and all of its sources -/
namespace Block20

open Finset

variable {α : Type} [DecidableEq α] {G : Graph α} {s a b : Finset α} {c r : α}
  {d k i j l w m : ℕ}

theorem Good.of_count_one (hs : Good G s) (big : 2 ≤ s.card) (bc : count G s = 1) :
    Complete G s := by
  by_contra nc
  obtain ⟨c,a,b,z⟩ := hs.split big nc
  have := ((z.left_good hs).domain z.left).1
  have := ((z.flip.left_good hs).domain z.right).1
  have := z.blocks_sum
  omega

omit [DecidableEq α] in
theorem Complete.twins (ha : Complete G a) (ra : r ∈ a) (ca : c ∈ a)
    (rc : r ≠ c) : Twins G a r c :=
  ⟨ra,ca,rc,ha _ ra _ ca rc,fun y hy yr yc ↦
    iff_of_true (ha r ra y hy yr.symm) (ha c ca y hy yc.symm)⟩

def tailVal (d k : ℕ) := (4+2*k)*2^d + tri k + k

theorem Tail.spec (h : Tail G s r d k) :
    r ∈ s ∧ Good G s ∧ s.card=d+k+2 ∧ count G s=k+1 ∧ H G s r=floorH d k ∧
    N G s + 1 = tailVal d k := by
  induction h with
  | @clique s r d comp rs sz =>
    have nh := comp.hit rs
    have num := comp.num
    rw [sz,show d+2-1=d+1 by omega,pow_succ] at nh
    rw [sz,pow_succ,pow_succ] at num
    exact ⟨rs,comp.good,sz,comp.single (by omega),by unfold floorH; omega,
      by unfold tailVal; rw [tri]; omega⟩
  | @edge s a b r c d k z ha two ra rc _ ih =>
    obtain ⟨_,gb,sz,bc,hb,nb⟩ := ih
    have h₁ : H G a c = 2 := by rw [ha.hit z.ca,two]; rfl
    have n₁ := ha.num
    rw [two] at n₁
    have h₂ := z.twin_hit (ha.twins ra z.ca rc)
    have n := z.num
    have dom := z.size
    have bc' := z.blocks_sum
    rw [ha.single z.left] at bc'
    unfold floorH at hb
    refine ⟨z.asub ra,z.good ha.good gb,by omega,by omega,?_,?_⟩
    · rw [h₁,hb] at h₂
      unfold floorH
      omega
    · rw [h₁,hb] at n
      unfold tailVal at *
      rw [tri]
      norm_num at n₁
      nlinarith

/-- A chosen terminal clique and, across its joint, the remaining bridge chain and clique. -/
def Ends (G : Graph α) (s : Finset α) (i j l : ℕ) : Prop :=
  ∃ c a b, Split G s c a b ∧ Complete G a ∧ a.card=i+2 ∧ Tail G b c j l

/-- k=0 is one clique. Otherwise only balanced terminal cliques can occur. -/
inductive Minimum (G : Graph α) : Finset α → ℕ → ℕ → Prop
  | one {s : Finset α} {d : ℕ} (cl : Complete G s) (sz : s.card=d+2) : Minimum G s d 0
  | many {s : Finset α} {i j l : ℕ} (e : Ends G s i j l) (bal : Balanced i j) :
      Minimum G s (i+j) (l+1)

theorem Ends.spec (e : Ends G s i j l) :
    Good G s ∧ s.card=i+j+(l+1)+2 ∧ count G s=l+1+1 ∧
      N G s + (l+1+1) = roof (i+j) (l+1) 0 (cutCost 0 i j) := by
  obtain ⟨c,a,b,z,comp,sz,ht⟩ := e
  obtain ⟨_,gb,sb,bc,hb,nb⟩ := ht.spec
  have ha := comp.hit z.ca
  have na := comp.num
  have size := z.size
  have blocks := z.blocks_sum
  rw [comp.single z.left] at blocks
  rw [sz,pow_succ,pow_succ] at na
  rw [sz,show i+2-1=i+1 by omega,pow_succ] at ha
  have n := z.num
  rw [ha,hb] at n
  refine ⟨z.good comp.good gb,by omega,by omega,?_⟩
  unfold roof cutCost
  unfold tailVal at nb
  unfold floorH at n
  rw [pow_add, tri]
  nlinarith


theorem Minimum.spec (h : Minimum G s d k) :
    Good G s ∧ s.card=d+k+2 ∧ count G s=k+1 ∧
      N G s + (k+1) = roof d k 0 (mid d) := by
  cases h with
  | @one d ha sz =>
    have n := ha.num
    rw [sz,pow_succ,pow_succ] at n
    exact ⟨ha.good,sz,ha.single (by omega),by unfold roof; rw [tri]; omega⟩
  | @many i j l e bal =>
    rw [← (mid_iff i j).mpr bal]
    exact e.spec

theorem Split.small_rigidity (z : Split G s c a b) (p : Profile G a c i k)
    (q : Profile G b c j l)
    (tight : N G s + (k+l+1+1) = roof (i+j) (k+l+1) 0 (mid (i+j))) :
    Tail G a c i k ∧ Tail G b c j l ∧ Balanced i j := by
  obtain ⟨u,ku,eu⟩ := p.excess
  obtain ⟨v,lv,ev⟩ := q.excess
  have a₁ := p.bottom
  have b₁ := q.bottom
  have num := z.num
  rw [eu] at a₁
  rw [ev] at b₁
  rw [eu,ev] at num
  have ph : pivot i j u v ≤ H G s c := by
    rw [z.hit,eu,ev]
    exact (root_strict i j u v).le
  have cond := (lower_combine ku lv a₁ b₁ num ph (mid_adm (i+j))).2
    (by simpa only [zero_mul, Nat.add_zero] using tight)
  exact ⟨p.rigid (by rw [eu,cond.1]; rfl), q.rigid (by rw [ev,cond.2.1]; rfl),
    (mid_iff i j).mp cond.2.2.1⟩

theorem Good.minimum_iff (hs : Good G s)
    (sz : s.card=d+k+2) (bc : count G s=k+1) :
    N G s + (k+1) = roof d k 0 (mid d) ↔ Minimum G s d k := by
  refine ⟨fun h ↦ ?_,fun h ↦ h.spec.2.2.2⟩
  have big : 2 ≤ s.card := by omega
  by_cases comp : Complete G s
  · have := comp.single big
    have eq : k=0 := by omega
    subst k
    exact .one comp sz
  obtain ⟨r,rs⟩ := card_pos.mp (by omega : 0 < s.card)
  obtain ⟨c,a,b,z,cl,_⟩ := hs.leaf_split big comp rs
  obtain ⟨j,l,q⟩ := (z.flip.left_good hs).profiles z.right z.cb
  let i := a.card-2
  have ca : a.card=i+2 := Nat.sub_add_cancel z.left |>.symm
  have p := cl.profile z.ca ca
  have ⟨n,m⟩ := z.domain p q
  have eqd : d=i+j := by omega
  have eqk : k=l+1 := by omega
  rw [eqd,eqk] at h ⊢
  have rig := z.small_rigidity p q (by simpa only [Nat.zero_add] using h)
  exact .many ⟨c,a,b,z,cl,ca,rig.2.1⟩ rig.2.2

end Block20
