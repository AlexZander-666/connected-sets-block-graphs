import LowerCases

/-! # The maximum, with the location of every leaf -/
namespace Block20
open Finset

variable {α : Type} [DecidableEq α] {G : Graph α} {s a b : Finset α} {c r : α}
  {d k i j l : ℕ}

/-- A clique on d+2 vertices and k extra leaves adjacent to the same clique vertex. -/
def Fan (G : Graph α) (s : Finset α) (r : α) (d k : ℕ) : Prop :=
  s.card=d+k+2 ∧ ∃ t ⊆ s, r ∈ t ∧ t.card=d+2 ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (G.adj x y ↔ x=r ∨ y=r ∨ (x ∈ t ∧ y ∈ t))

def Maximum (G : Graph α) (s : Finset α) (d k : ℕ) := ∃ r, Fan G s r d k

omit [DecidableEq α] in
theorem Fan.center (h : Fan G s r d k) : r ∈ s := by
  obtain ⟨_,_,p,u,_⟩ := h
  exact p u

omit [DecidableEq α] in
theorem Complete.fan (ha : Complete G s) (rs : r ∈ s) (sz : s.card=d+2) :
    Fan G s r d 0 :=
  ⟨sz,s,Subset.refl _,rs,sz,fun x hx y hy ne ↦
    iff_of_true (ha x hx y hy ne) (.inr (.inr ⟨hx,hy⟩))⟩

theorem at_center {t : Finset α} {x y : α} (sz : t.card=2) (rt : r ∈ t)
    (xt : x ∈ t) (yt : y ∈ t) (ne : x ≠ y) : x=r ∨ y=r := by
  have sub : ({x,y} : Finset α) ⊆ t := insert_subset xt (singleton_subset_iff.mpr yt)
  have eq := eq_of_subset_of_card_le sub (by rw [sz,card_pair ne])
  have hh : r ∈ ({x,y} : Finset α) := eq.symm ▸ rt
  simp only [mem_insert, mem_singleton] at hh
  exact hh.imp Eq.symm Eq.symm

theorem Fan.star (h : Fan G s r 0 k) :
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (G.adj x y ↔ x=r ∨ y=r) := by
  obtain ⟨_,t,_,rt,sz,adj⟩ := h
  intro x hx y hy xy
  rw [adj x hx y hy xy]
  exact ⟨fun e ↦ e.elim .inl (fun h ↦ h.elim .inr
    (fun z ↦ at_center sz rt z.1 z.2 xy)),fun e ↦ e.imp_right .inl⟩

theorem Split.join_star (z : Split G s c a b) (p : Fan G a c d k)
    (q : Fan G b c 0 l) : Fan G s c d (k+l+1) := by
  have nq := q.1
  obtain ⟨na,t,ta,ct,nt,adj⟩ := p
  have sz := z.size
  have bb := q.star
  have cov := z.cover
  have sep := z.sep
  have rev : ∀ x ∈ b, ∀ y ∈ a, G.adj x y → x=c ∨ y=c := z.flip.sep
  have ca := z.ca
  have cb := z.cb
  have inter := z.meet
  refine ⟨by omega,t,ta.trans z.asub,ct,nt,?_⟩
  simp only [Finset.subset_iff] at ta
  intro x xs y ys xy
  grind

theorem Split.join_fan (z : Split G s c a b) (p : Fan G a c i k)
    (q : Fan G b c j l) (zero : i=0 ∨ j=0) : Fan G s c (i+j) (k+l+1) := by
  rcases zero with rfl | rfl
  · rw [Nat.zero_add, Nat.add_comm k l]
    exact z.flip.join_star q p
  · exact z.join_star p q


theorem Good.fan_if {s : Finset α} {r : α} {d k : ℕ}
    (hs : Good G s) (rs : r ∈ s) (p : Profile G s r d k)
    (top : N G s + 1=cap d k) (peak : H G s r=peakH d k) : Fan G s r d k := by
  have sz := p.size
  have bc := p.blocks
  have big : 2 ≤ s.card := by omega
  by_cases cl : Complete G s
  · have := cl.single big
    have k0 : k=0 := by omega
    subst k
    exact cl.fan rs sz
  obtain ⟨c,a,b,z,rt⟩ := hs.root_split big cl rs
  obtain ⟨i,u,A⟩ := (z.left_good hs).profiles z.left z.ca
  obtain ⟨j,v,B⟩ := (z.flip.left_good hs).profiles z.right z.cb
  have ⟨n,m⟩ := z.domain A B
  have eqd : d=i+j := by omega
  have eqk : k=u+v+1 := by omega
  rw [eqd,eqk] at top peak ⊢
  obtain ⟨an,bn,ah,bh,zero⟩ :=
    (upper_combine A.at_least B.at_least A.hi B.hi A.top B.top z.num).2.mp top
  have rc : r=c := rt.resolve_right fun tw ↦ by
    have ht := z.twin_hit tw
    rw [peak,peak_mul,← ah,← bh] at ht
    have := A.at_least
    have := B.at_least
    nlinarith
  rw [rc]
  exact z.join_fan (Good.fan_if (z.left_good hs) z.ca A an ah)
    (Good.fan_if (z.flip.left_good hs) z.cb B bn bh) zero
termination_by s.card
decreasing_by
  · exact z.lt
  · exact z.flip.lt

theorem Good.max_if (hs : Good G s) (sz : s.card=d+k+2) (bc : count G s=k+1)
    (top : N G s + 1=cap d k) : Maximum G s d k := by
  have big : 2 ≤ s.card := by omega
  by_cases cl : Complete G s
  · have := cl.single big
    have k0 : k=0 := by omega
    subst k
    obtain ⟨r,rs⟩ := card_pos.mp (by omega : 0 < s.card)
    exact ⟨r,cl.fan rs sz⟩
  obtain ⟨c,a,b,z⟩ := hs.split big cl
  obtain ⟨i,u,A⟩ := (z.left_good hs).profiles z.left z.ca
  obtain ⟨j,v,B⟩ := (z.flip.left_good hs).profiles z.right z.cb
  have ⟨n,m⟩ := z.domain A B
  have eqd : d=i+j := by omega
  have eqk : k=u+v+1 := by omega
  rw [eqd,eqk] at top ⊢
  obtain ⟨an,bn,ah,bh,zero⟩ :=
    (upper_combine A.at_least B.at_least A.hi B.hi A.top B.top z.num).2.mp top
  exact ⟨c,z.join_fan (Good.fan_if (z.left_good hs) z.ca A an ah)
    (Good.fan_if (z.flip.left_good hs) z.cb B bn bh) zero⟩


theorem Fan.peel (h : Fan G s r d (k+1)) :
    ∃ a b, Split G s r a b ∧ Complete G a ∧ a.card=2 ∧ Fan G b r d k := by
  obtain ⟨sz,t,ts,rt,nt,adj⟩ := h
  obtain ⟨x,xs,xt⟩ := (ssubset_iff_of_subset ts).mp
    ⟨ts, fun st ↦ by have := card_le_card st; omega⟩
  have rx : r ≠ x := fun e ↦ xt (e ▸ rt)
  have rs := ts rt
  have cn := card_erase_add_one xs
  have newsz : (s.erase x).card = d+k+2 := by omega
  have pair : ({r,x} : Finset α).card = 2 := card_pair rx
  have pairSub : ({r,x} : Finset α) ⊆ s :=
    insert_subset rs (singleton_subset_iff.mpr xs)
  refine ⟨{r,x},s.erase x,⟨?_,?_,pair.ge,by omega,?_⟩,?_,pair,?_
    ⟩
  · simp only [mem_insert,mem_singleton,mem_erase]; grind
  · simp only [mem_insert,mem_singleton,mem_erase]; grind
  · intro u hu v hv e
    have h₁ := pairSub hu
    have h₂ := mem_erase.mp hv
    simp only [mem_insert, mem_singleton] at hu
    have ij : u ≠ v := fun eq ↦ G.irr v (eq ▸ e)
    have := (adj u h₁ v h₂.2 ij).mp e
    grind
  · intro u hu v hv ne
    apply (adj u (pairSub hu) v (pairSub hv) ne).mpr
    exact (at_center pair (mem_insert_self _ _) hu hv ne).imp_right .inl
  · exact ⟨newsz,t,subset_erase.mpr ⟨ts,xt⟩,rt,nt,
      fun u hu v hv ↦ adj u (mem_erase.mp hu).2 v (mem_erase.mp hv).2⟩

theorem Fan.spec (h : Fan G s r d k) :
    Good G s ∧ count G s=k+1 ∧ H G s r=peakH d k ∧ N G s + 1=cap d k := by
  induction k generalizing s with
  | zero =>
    have rs := h.center
    obtain ⟨sz,t,ts,_,nt,adj⟩ := h
    have st : t=s := eq_of_subset_of_card_le ts (by omega)
    subst t
    have cl : Complete G s := fun x hx y hy ne ↦
      (adj _ hx _ hy ne).mpr (.inr (.inr ⟨hx,hy⟩))
    have hit := cl.hit rs
    have num := cl.num
    rw [sz, show d+0+2-1=d+0+1 by omega] at hit
    rw [sz,pow_succ,pow_succ] at num
    exact ⟨cl.good,cl.single (by omega),hit,by
      unfold cap peakH floorH
      rw [pow_succ]
      omega⟩
  | succ k ih =>
    obtain ⟨a,b,z,cl,two,rem⟩ := h.peel
    obtain ⟨gb,cb,hb,nb⟩ := ih rem
    have pa := cl.profile (d:=0) z.ca two
    have pb := gb.profile rem.center rem.1 cb
    have nh : H G a r=peakH 0 0 := by rw [cl.hit z.ca,two]; rfl
    have na : N G a + 1=cap 0 0 := by rw [cl.num,two]; rfl
    have top := (upper_combine pa.at_least pb.at_least pa.hi pb.hi pa.top pb.top z.num).2.mpr
      ⟨na,nb,nh,hb,.inl rfl⟩
    have peak := peak_mul 0 d 0 k
    simp only [Nat.zero_add] at top peak
    exact ⟨z.good cl.good gb,by rw [z.blocks_sum,cl.single z.left,cb]; omega,
      by rw [z.hit,nh,hb,peak],top⟩

theorem Good.maximum_iff (hs : Good G s) (sz : s.card=d+k+2) (bc : count G s=k+1) :
    N G s + 1=cap d k ↔ Maximum G s d k :=
  ⟨hs.max_if sz bc,fun h ↦ h.elim fun _ p ↦ p.spec.2.2.2⟩

end Block20
