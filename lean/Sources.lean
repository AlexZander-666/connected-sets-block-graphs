import Main

/-! # Exact root counts for the compressed endpoint records -/
namespace Block20
open Finset

variable {α : Type} [DecidableEq α] {G : Graph α} {s a b t : Finset α} {c r : α}
  {i j k l d : ℕ}

/-- At a joint the left and right chain lengths add to the total distance. -/
def Joint (G : Graph α) (s : Finset α) (r : α) (i j l : ℕ) : Prop :=
  ∃ u v a b, u+v=l ∧ Split G s r a b ∧ Tail G a r i u ∧ Tail G b r j v

theorem Joint.hit (p : Joint G s r i j l) :
    ∃ u v, u+v=l ∧ H G s r = (2*2^i+u)*(2*2^j+v) := by
  obtain ⟨u,v,a,b,e,z,ha,hb⟩ := p
  exact ⟨u,v,e,by rw [z.hit,ha.spec.2.2.2.2.1,hb.spec.2.2.2.2.1]; rfl⟩

theorem roots_on_right (z : Split G s c a b) (pa : Tail G a c i k)
    (pb : Tail G b c j l) (rb : r ∈ b) :
    Oriented G s r j i (k+l) ∨ Joint G s r i j (k+l) := by
  induction pb generalizing s a k with
  | @clique b c j cl cb size =>
    by_cases eq : r=c
    · subst r
      exact .inr ⟨k,0,a,b,rfl,z,pa,.clique cl cb size⟩
    · exact .inl ⟨c,b,a,z.flip,cl,size,rb,eq,pa⟩
  | @edge b u v x y j l w comp two xu xy rest ih =>
    by_cases eq : r=x
    · subst r
      exact .inr ⟨k,l+1,a,b,rfl,z,pa,.edge w comp two xu xy rest⟩
    have rv : r ∈ v := by
      rcases (w.cover r).mp rb with p|p
      · have ry := at_center two xu p w.ca
        have e : r=y := by by_contra ne; exact (ry ne).elim eq (Ne.symm xy)
        exact e.symm ▸ w.cb
      · exact p
    have mid := z.flip.restrict w.asub xu w.left
    have along := Tail.edge mid comp two w.ca xy.symm pa
    have cut := (z.flip.regroup w.flip xu).flip
    rw [show k+(l+1)=k+1+l by omega]
    exact ih cut along rv

/-- No root is discarded at the unweighted endpoint. -/
theorem Ends.root_cases (e : Ends G s i j l) (rs : r ∈ s) :
    Oriented G s r i j l ∨ Oriented G s r j i l ∨ Joint G s r i j l := by
  obtain ⟨c,a,b,z,cl,sz,p⟩ := e
  by_cases rb : r ∈ b
  · right
    simpa using roots_on_right z (.clique cl z.ca sz) p rb
  · have ra := ((z.cover r).mp rs).resolve_right rb
    exact .inl ⟨c,a,b,z,cl,sz,ra,fun eq ↦ rb (eq.symm ▸ z.cb),p⟩

theorem Ends.root_counts (e : Ends G s i j l) (rs : r ∈ s) :
    H G s r = 2*2^(i+j) + (l+1)*2^i ∨
    H G s r = 2*2^(i+j) + (l+1)*2^j ∨
    ∃ u v, u+v=l ∧ H G s r = (2*2^i+u)*(2*2^j+v) := by
  rcases e.root_cases rs with p|p|p
  · exact .inl p.hit
  · exact .inr (.inl (by simpa only [Nat.add_comm j i] using p.hit))
  · exact .inr (.inr p.hit)

/-- A universal vertex and a different named vertex contribute every subset
containing this fixed pair, irrespective of the other edges. -/
theorem both_universal (cs : c ∈ s) (rs : r ∈ s) (rc : r ≠ c)
    (adj : ∀ y ∈ s, y ≠ c → G.adj c y) (sz : s.card=d+2) :
    (both G s r c).card = 2^d := by
  have comp : Complete (completeGraph α) s := fun _ _ _ _ ne ↦ ne
  have eq : both G s r c = both (completeGraph α) s r c := by
    ext u
    rw [mem_both,mem_both]
    refine ⟨fun h ↦ ⟨h.1,h.2.1,h.2.2.1,conn_mono_complete comp h.1⟩,?_⟩
    rintro ⟨sub,ru,cu,_⟩
    refine ⟨sub,ru,cu,?_⟩
    intro f hf x hx y hy fx
    have fc : f c := if e : x=c then e ▸ fx else hf x hx c cu (G.sym (adj x (sub hx) e)) fx
    exact if e : y=c then e.symm ▸ fc else hf c cu y hy (adj y (sub hy) e) fc
  have count := (comp.twins rs cs rc).half
  rw [comp.hit cs,sz,show d+2-1=d+1 by omega,pow_succ] at count
  rw [eq]
  omega

/-- Avoiding a universal center leaves the clique minus the center and isolated leaves.
The private clique vertices and the additional leaves are counted separately. -/
theorem Fan.root_counts (f : Fan G s c d k) :
    ∃ t ⊆ s, c ∈ t ∧ t.card=d+2 ∧ H G s c = 2^(d+k+1) ∧
      (∀ r ∈ t, r ≠ c → H G s r = 2^d*(1+2^k)) ∧
      (∀ r ∈ s, r ∉ t → H G s r = 1+2^(d+k)) := by
  have hc := f.spec.2.2.1
  obtain ⟨sz,t,ts,ct,nt,edge⟩ := f
  have cs := ts ct
  have all : ∀ y ∈ s, y ≠ c → G.adj c y :=
    fun y ys ne ↦ (edge c cs y ys ne.symm).mpr (.inl rfl)
  have avoid {u : Finset α} (us : u ⊆ s.erase c) (con : Conn G u)
      {x y : α} (xu : x ∈ u) (yu : y ∈ u) : x=y ∨ x ∈ t ∧ y ∈ t := by
    let P := fun q ↦ x=q ∨ x ∈ t ∧ q ∈ t
    have stable : Stable G u P := by
      intro p hp q hq pq
      obtain ⟨pc,ps⟩ := mem_erase.mp (us hp)
      obtain ⟨qc,qs⟩ := mem_erase.mp (us hq)
      have ne : p ≠ q := fun e ↦ G.irr q (e ▸ pq)
      have pair := (((edge p ps q qs ne).mp pq).resolve_left pc).resolve_left qc
      rintro (e|h)
      · exact .inr ⟨e.symm ▸ pair.1,pair.2⟩
      · exact .inr ⟨h.1,pair.2⟩
    exact con P stable _ xu _ yu (.inl rfl)
  refine ⟨t,ts,ct,nt,hc,?_,?_⟩
  · intro r rt rc
    have eq : hits G (s.erase c) r = hits G (t.erase c) r := by
      ext u
      rw [mem_hits,mem_hits]
      constructor
      · rintro ⟨sub,ru,co⟩
        refine ⟨?_,ru,co⟩
        intro x xu
        exact mem_erase.mpr ⟨(mem_erase.mp (sub xu)).1,
          (avoid sub co ru xu).elim (fun e ↦ e ▸ rt) And.right⟩
      · exact fun h ↦ ⟨h.1.trans (erase_subset_erase c ts),h.2⟩
    have cl : Complete G (t.erase c) := by
      intro x hx y hy ne
      have xt := (mem_erase.mp hx).2
      have yt := (mem_erase.mp hy).2
      exact (edge x (ts xt) y (ts yt) ne).mpr (.inr (.inr ⟨xt,yt⟩))
    have num : H G (s.erase c) r = 2^d := by
      have hr := cl.hit (mem_erase.mpr ⟨rc,rt⟩)
      rw [card_erase_of_mem ct,nt,show d+2-1-1=d by omega] at hr
      exact (congrArg Finset.card eq).trans hr
    rw [partitionH G s r c,both_universal cs (ts rt) rc all sz,num,pow_add]
    ring
  · intro r rs rt
    have rc : r ≠ c := fun e ↦ rt (e.symm ▸ ct)
    have eq : hits G (s.erase c) r = hits G {r} r := by
      ext u
      rw [mem_hits,mem_hits]
      constructor
      · rintro ⟨sub,ru,co⟩
        refine ⟨?_,ru,co⟩
        intro x xu
        exact mem_singleton.mpr ((avoid sub co ru xu).resolve_right (fun h ↦ rt h.1)).symm
      · exact fun h ↦ ⟨h.1.trans (singleton_subset_iff.mpr (mem_erase.mpr ⟨rc,rs⟩)),h.2⟩
    have num : H G (s.erase c) r = 1 :=
      (congrArg Finset.card eq).trans (unit_profile G r).2.1
    rw [partitionH G s r c,both_universal cs rs rc all sz,num,Nat.add_comm]

/-- Move the joint to any specified distance from the first limit clique. -/
theorem move_joint (z : Split G s c a b) (pa : Tail G a c i k)
    (pb : Tail G b c j l) {p q : ℕ} (e : p+q=l) :
    ∃ r a' b', Split G s r a' b' ∧ Tail G a' r i (k+p) ∧ Tail G b' r j q := by
  induction pb generalizing s a k p q with
  | @clique b c j cl cb size =>
    rw [show p=0 by omega,show q=0 by omega]
    exact ⟨c,a,b,z,pa,.clique cl cb size⟩
  | @edge b u v x y j l w comp two xu xy rest ih =>
    cases p with
    | zero =>
      rw [show q=l+1 by omega]
      exact ⟨x,a,b,z,pa,.edge w comp two xu xy rest⟩
    | succ p =>
      have mid := z.flip.restrict w.asub xu w.left
      have along := Tail.edge mid comp two w.ca xy.symm pa
      have cut := (z.flip.regroup w.flip xu).flip
      rw [show k+p.succ=k+1+p by omega]
      exact ih cut along (by omega)

theorem Ends.each_joint (e : Ends G s i j l) {p q : ℕ} (sum : p+q=l) :
    ∃ r ∈ s, H G s r = (2*2^i+p)*(2*2^j+q) := by
  obtain ⟨c,a,b,z,cl,sz,h⟩ := e
  obtain ⟨r,A,B,w,left,right⟩ := move_joint z (.clique cl z.ca sz) h sum
  rw [Nat.zero_add] at left
  exact ⟨r,w.cs,by rw [w.hit,left.spec.2.2.2.2.1,right.spec.2.2.2.2.1]; rfl⟩

/-- The only factors that multiply the varying branch in the two contexts.
The shifts by 1 account for the empty choice in a clique slot. -/
theorem exact_outer_weights {x P : ℝ} (hx : 1 ≤ x) (hp : 1 ≤ P) (h u S : ℝ) :
    (1 ≤ x*P ∧ S+u+x*(P*h) = S+(u+(x*P)*h)) ∧
    (1 ≤ (x+1)*P ∧
      (P*(1+h)-1+(S+u)) + x*(P*(1+h)) =
        ((x+1)*P-1+S) + (u+((x+1)*P)*h)) := by
  have h₁ : 1 ≤ x*P := one_le_mul_of_one_le_of_one_le hx hp
  exact ⟨⟨h₁,by ring⟩,⟨by nlinarith,by ring⟩⟩

/-- The length of all maximal block lists, with each shared vertex included
in every block which contains it. -/
theorem Good.block_entries {s : Finset α} (g : Good G s) (big : 2 ≤ s.card) :
    (∑ a ∈ blocks G s, a.card) + 1 = s.card + count G s := by
  by_cases h : Complete G s
  · have single : blocks G s = {s} := Finset.ext fun t ↦ mem_blocks.trans
      (Iff.trans ⟨fun ht ↦ Finset.Subset.antisymm ht.1
          (ht.2.2 s (Subset.refl s) (h.robust big) ht.1),
        fun ht ↦ ht.symm ▸ (show Block G s s from
          ⟨Subset.refl s, h.robust big, fun _ hb _ _ ↦ hb⟩)⟩ mem_singleton.symm)
    rw [single,sum_singleton,h.single big]
  obtain ⟨c,a,b,z⟩ := g.split big h
  have pair : blocks G s = blocks G a ∪ blocks G b :=
    Finset.ext fun _ ↦ mem_blocks.trans
      (z.block_iff.trans ((or_congr mem_blocks.symm mem_blocks.symm).trans mem_union.symm))
  have dis : Disjoint (blocks G a) (blocks G b) :=
    Finset.disjoint_left.mpr fun _ x y ↦
      z.disjoint_big (mem_blocks.mp x).1 (mem_blocks.mp y).1 (mem_blocks.mp x).2.1.1
  have left := Good.block_entries (z.left_good g) z.left
  have right := Good.block_entries (z.flip.left_good g) z.right
  have sz := z.size
  rw [pair,sum_union dis,z.blocks_sum]
  omega
termination_by s.card
decreasing_by
  · exact z.lt
  · exact z.flip.lt

theorem Domain.output_bound {n b : ℕ} (g : Domain G s n b) :
    (∑ a ∈ blocks G s, a.card) ≤ 2*n-2 ∧ N G s < 2^n := by
  have valid := g.valid
  obtain ⟨sz,hn,good,bc⟩ := g
  have slots := good.block_entries (by omega)
  have sub : sets G s ⊆ s.powerset.erase ∅ := by
    intro u hu
    obtain ⟨us,ne,_⟩ := mem_sets.mp hu
    exact mem_erase.mpr ⟨ne.ne_empty, mem_powerset.mpr us⟩
  have count₁ := card_le_card sub
  have count₂ := card_erase_add_one (mem_powerset.mpr (Finset.empty_subset s))
  rw [card_powerset,sz] at count₂
  unfold N
  omega

end Block20
