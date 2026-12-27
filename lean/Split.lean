import Base

/-! # Separators, robustness and the exact number of blocks -/

namespace Block20
open Finset
open scoped Classical
variable {α : Type} [DecidableEq α] {G : Graph α} {s a b t : Finset α} {c r : α}

@[simp] theorem mem_blocks : t ∈ blocks G s ↔ Block G s t :=
  (mem_filter.trans ⟨fun h ↦ h.2, fun h ↦ ⟨mem_powerset.mpr h.1, h⟩⟩)

omit [DecidableEq α] in
@[simp] theorem mem_sets : t ∈ sets G s ↔ t ⊆ s ∧ t.Nonempty ∧ Conn G t :=
  mem_filter.trans (and_congr_left' mem_powerset)

@[simp] theorem mem_hits : t ∈ hits G s r ↔ t ⊆ s ∧ r ∈ t ∧ Conn G t := by
  simp only [hits, mem_filter, mem_sets]
  grind

theorem conn_mono_complete (h : Complete G s) (ht : t ⊆ s) : Conn G t :=
  fun _ f x hx y hy hc ↦
    if hxy : x = y then hxy ▸ hc else f x hx y hy (h x (ht hx) y (ht hy) hxy) hc

namespace Split
variable (w : Split G s c a b)
include w

omit [DecidableEq α] in
theorem flip : Split G s c b a :=
  ⟨fun x ↦ (w.cover x).trans or_comm, fun x ↦ and_comm.trans (w.meet x),
    w.right, w.left, fun _ hx _ hy adj ↦ (w.sep _ hy _ hx (G.sym adj)).symm⟩

omit [DecidableEq α] in
theorem ca : c ∈ a := ((w.meet c).mpr rfl).1
omit [DecidableEq α] in
theorem cb : c ∈ b := ((w.meet c).mpr rfl).2
omit [DecidableEq α] in
theorem cs : c ∈ s := (w.cover c).mpr (.inl w.ca)
omit [DecidableEq α] in
theorem asub : a ⊆ s := fun x hx ↦ (w.cover x).mpr (.inl hx)
omit [DecidableEq α] in
theorem bsub : b ⊆ s := w.flip.asub

theorem union_eq : a ∪ b = s := Finset.ext fun x ↦ mem_union.trans (w.cover x).symm

theorem inter_eq : a ∩ b = {c} :=
  Finset.ext fun x ↦ mem_inter.trans ((w.meet x).trans mem_singleton.symm)

theorem size : s.card + 1 = a.card + b.card := by
  simpa only [w.union_eq, w.inter_eq, card_singleton] using card_union_add_card_inter a b

theorem lt : a.card < s.card := by
  have := w.size
  have := w.right
  omega


/-- Project a connected set onto either side. -/
theorem project (ht : t ⊆ s) (h : Conn G t) : Conn G (t ∩ a) := by
  intro f hf x hx y hy fx
  let g : α → Prop := fun v ↦ if v ∈ a then f v else f c
  have ext : Stable G t g := by
    have cover : ∀ x ∈ t, x ∈ a ∨ x ∈ b := fun i hi ↦ (w.cover i).mp (ht hi)
    have cross : ∀ i ∈ t, ∀ j ∈ t, i ∈ a → j ∉ a → G.adj i j → i = c :=
      fun i hi j hj ia ja ij ↦
        (w.sep i ia j ((cover j hj).resolve_left ja) ij).resolve_right
          (fun e ↦ ja (e.symm ▸ w.ca))
    have back : ∀ i ∈ t, ∀ j ∈ t, i ∉ a → j ∈ a → G.adj i j → j = c :=
      fun _ hi _ hj ia ja ij ↦ cross _ hj _ hi ja ia (G.sym ij)
    unfold Stable at *
    simp only [mem_inter] at hf
    unfold g
    grind
  have m := h g ext x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
  simpa only [g, if_pos (mem_inter.mp hy).2] using
    m (by simpa only [g, if_pos (mem_inter.mp hx).2] using fx)

theorem left_conn (hs : Conn G s) : Conn G a := by
  simpa only [Finset.inter_eq_right.mpr w.asub] using w.project (Subset.refl s) hs

/-- A connected set which misses the joint cannot cross it. -/
theorem one_side (ht : t ⊆ s) (hc : c ∉ t) (h : Conn G t) : t ⊆ a ∨ t ⊆ b := by
  have st : Stable G t (fun x ↦ x ∈ a) :=
    fun x hx y hy adj xa ↦ ((w.cover y).mp (ht hy)).resolve_right fun yb ↦
      (w.sep _ xa _ yb adj).elim (fun e ↦ hc (e ▸ hx)) (fun e ↦ hc (e ▸ hy))
  exact if e : ∃ x ∈ t, x ∈ a then
    .inl (e.elim fun x hx ↦ fun y hy ↦ h _ st x hx.1 y hy hx.2)
    else .inr (fun y hy ↦ ((w.cover y).mp (ht hy)).resolve_left
      (fun ya ↦ e ⟨y, hy, ya⟩))

theorem robust_side (ht : t ⊆ s) (h : Robust G t) : t ⊆ a ∨ t ⊆ b :=
  (w.one_side ((erase_subset c t).trans ht) (notMem_erase _ _) (h.2.2 c)).imp
    (fun p x hx ↦ if e : x = c then e.symm ▸ w.ca else p (mem_erase.mpr ⟨e, hx⟩))
    (fun p x hx ↦ if e : x = c then e.symm ▸ w.cb else p (mem_erase.mpr ⟨e, hx⟩))

omit [DecidableEq α] in
theorem disjoint_big (ha : t ⊆ a) (hb : t ⊆ b) (ht : 2 ≤ t.card) : False :=
  (Nat.not_succ_le_self 1) (ht.trans (Finset.card_le_one.mpr
    fun u hu v hv ↦ ((w.meet u).mp ⟨ha hu, hb hu⟩).trans
      ((w.meet v).mp ⟨ha hv, hb hv⟩).symm))


theorem lift_block (ht : Block G a t) : Block G s t :=
  ⟨ht.1.trans w.asub, ht.2.1, fun u hu ru tu ↦
    ht.2.2 u ((w.robust_side hu ru).resolve_right
      (fun ub ↦ w.disjoint_big ht.1 (tu.trans ub) ht.2.1.1)) ru tu⟩

theorem lower_block (ht : Block G s t) (ha : t ⊆ a) : Block G a t :=
  ⟨ha, ht.2.1, fun u hu ↦ ht.2.2 u (hu.trans w.asub)⟩

theorem block_iff : Block G s t ↔ Block G a t ∨ Block G b t :=
  ⟨fun h ↦ (w.robust_side h.1 h.2.1).imp (w.lower_block h) (w.flip.lower_block h),
    fun h ↦ h.elim w.lift_block w.flip.lift_block⟩

theorem blocks_sum : count G s = count G a + count G b := by
  have pair : blocks G s = blocks G a ∪ blocks G b :=
    Finset.ext fun _ ↦ mem_blocks.trans
      (w.block_iff.trans ((or_congr mem_blocks.symm mem_blocks.symm).trans mem_union.symm))
  have dis : Disjoint (blocks G a) (blocks G b) :=
    Finset.disjoint_left.mpr fun _ x y ↦
      w.disjoint_big (mem_blocks.mp x).1 (mem_blocks.mp y).1 (mem_blocks.mp x).2.1.1
  exact (congrArg Finset.card pair).trans (card_union_of_disjoint dis)

theorem left_good (hs : Good G s) : Good G a :=
  ⟨w.left_conn hs.1, fun _ h ↦ hs.2 _ (w.lift_block h)⟩

end Split

theorem conn_glue (ha : Conn G a) (hb : Conn G b) (ca : c ∈ a) (cb : c ∈ b) :
    Conn G (a ∪ b) := by
  intro f hf x hx y hy fx
  have fa := ha f (fun _ hu _ hv ↦ hf _ (mem_union_left _ hu) _ (mem_union_left _ hv))
  have fb := hb f (fun _ hu _ hv ↦ hf _ (mem_union_right _ hu) _ (mem_union_right _ hv))
  have fc := (mem_union.mp hx).elim (fun h ↦ fa x h c ca fx) (fun h ↦ fb x h c cb fx)
  exact (mem_union.mp hy).elim (fun h ↦ fa c ca y h fc) (fun h ↦ fb c cb y h fc)

theorem Split.good (w : Split G s c a b) (ha : Good G a) (hb : Good G b) : Good G s :=
  ⟨w.union_eq ▸ conn_glue ha.1 hb.1 w.ca w.cb, fun _ h ↦
    (w.block_iff.mp h).elim (ha.2 _) (hb.2 _)⟩

theorem Complete.robust (h : Complete G s) (hs : 2 ≤ s.card) : Robust G s :=
  ⟨hs, conn_mono_complete h (Subset.refl s), fun x ↦ conn_mono_complete h (erase_subset x s)⟩

theorem Complete.good (h : Complete G s) : Good G s :=
  ⟨conn_mono_complete h (Subset.refl s),
    fun _ ha u hu v hv ↦ h u (ha.1 hu) v (ha.1 hv)⟩

theorem Complete.single (h : Complete G s) (hs : 2 ≤ s.card) : count G s = 1 := by
  have e : blocks G s = {s} := Finset.ext fun t ↦ mem_blocks.trans
    (Iff.trans ⟨fun ht ↦ Finset.Subset.antisymm ht.1
        (ht.2.2 s (Subset.refl s) (h.robust hs) ht.1),
      fun ht ↦ ht.symm ▸ (show Block G s s from
        ⟨Subset.refl s, h.robust hs, fun _ hb _ _ ↦ hb⟩)⟩ mem_singleton.symm)
  exact (congrArg Finset.card e).trans (card_singleton s)


theorem Good.split (hs : Good G s) (big : 2 ≤ s.card) (nc : ¬Complete G s) :
    ∃ c a b, Split G s c a b := by
  have ex : ∃ c, ¬ Conn G (s.erase c) := Classical.byContradiction fun none ↦
    nc (hs.2 s ⟨Subset.refl s, ⟨big, hs.1, fun c ↦
      Classical.byContradiction fun h ↦ none ⟨c,h⟩⟩, fun _ p _ _ ↦ p⟩)
  obtain ⟨c, cut⟩ := ex
  have cs : c ∈ s := Classical.byContradiction fun hn ↦
    cut (by simpa only [erase_eq_of_notMem hn] using hs.1)
  unfold Conn ConstantOn at cut
  push Not at cut
  obtain ⟨f,hf,x,hx,y,hy,fx,fy⟩ := cut
  let a := s.filter fun v ↦ v = c ∨ f v
  let b := s.filter fun v ↦ v = c ∨ ¬ f v
  have hx' := mem_erase.mp hx
  have hy' := mem_erase.mp hy
  refine ⟨c,a,b,?_,?_,?_,?_,?_⟩
  · simp only [a, b, mem_filter]; grind
  · simp only [a, b, mem_filter]; grind
  · exact one_lt_card.mpr ⟨x, mem_filter.mpr ⟨hx'.2,.inr fx⟩, c,
      mem_filter.mpr ⟨cs,.inl rfl⟩,hx'.1⟩
  · exact one_lt_card.mpr ⟨y, mem_filter.mpr ⟨hy'.2,.inr fy⟩, c,
      mem_filter.mpr ⟨cs,.inl rfl⟩,hy'.1⟩
  · intro u hu v hv uv
    have p := mem_filter.mp hu
    have q := mem_filter.mp hv
    exact or_iff_not_imp_left.mpr fun ne ↦ Classical.byContradiction fun ne' ↦
      (q.2.resolve_left ne') (hf u (mem_erase.mpr ⟨ne,p.1⟩)
        v (mem_erase.mpr ⟨ne',q.1⟩) uv (p.2.resolve_left ne))


/-- Rotate two consecutive separator decompositions. -/
theorem Split.regroup {p q : Finset α} {u : α} (w : Split G s c a b)
    (z : Split G a u p q) (cq : c ∈ q) : Split G s u p (q ∪ b) := by
  have ws := w.cover
  have zs := z.cover
  have wi := w.meet
  have zi := z.meet
  have wa := w.sep
  have za := z.sep
  refine ⟨?_,?_, z.left, z.right.trans (card_le_card (Finset.subset_union_left (s₁ := q) (s₂ := b))), ?_⟩
  · simp only [mem_union]; grind
  · simp only [mem_union]; grind
  · simp only [mem_union]; grind

theorem Split.keep_twins {p : Finset α} {u : α} (w : Split G s c a b)
    (pa : p ⊆ a) (cp : c ∈ p) (cr : c ≠ r) (cu : c ≠ u) (tw : Twins G p r u) :
    Twins G (p ∪ b) r u := by
  refine ⟨mem_union_left _ tw.1, mem_union_left _ tw.2.1, tw.2.2.1,
    tw.2.2.2.1, fun y hy yr yu ↦ ?_⟩
  rcases mem_union.mp hy with yp | yb
  · exact tw.2.2.2.2 y yp yr yu
  · have yn : y = c ∨ y ≠ c := eq_or_ne _ _
    rcases yn with e | ne
    · exact tw.2.2.2.2 y (by grind) yr yu
    · exact iff_of_false
        (fun adj ↦ ne ((w.sep _ (pa tw.1) _ yb adj).resolve_left cr.symm))
        (fun adj ↦ ne ((w.sep _ (pa tw.2.1) _ yb adj).resolve_left cu.symm))


theorem Good.split_right (hs : Good G s) (big : 2 ≤ s.card) (nc : ¬Complete G s)
    (rs : r ∈ s) : ∃ c a b, Split G s c a b ∧ r ∈ b := by
  obtain ⟨u,p,q,h⟩ := hs.split big nc
  exact ((h.cover r).mp rs).elim (fun x ↦ ⟨u,q,p,h.flip,x⟩) (fun x ↦ ⟨u,p,q,h,x⟩)

/-- Split at a cut root, or at a neighbour which is its true twin on the near side. -/
theorem Good.root_split {s : Finset α} {r : α} (hs : Good G s) (big : 2 ≤ s.card) (nc : ¬Complete G s)
    (rs : r ∈ s) : ∃ c a b, Split G s c a b ∧ (r = c ∨ Twins G a r c) := by
  obtain ⟨c,b,a,v,ra⟩ := hs.split_right big nc rs
  have w := v.flip
  by_cases e : r = c
  · exact ⟨c,a,b,w,.inl e⟩
  by_cases ha : Complete G a
  · exact ⟨c,a,b,w,.inr ⟨ra,w.ca,e,ha r ra c w.ca e,
      fun y hy yr yc ↦ iff_of_true (ha r ra y hy yr.symm) (ha c w.ca y hy yc.symm)⟩⟩
  obtain ⟨u,p,q,z,zr⟩ := Good.root_split (w.left_good hs) w.left ha ra
  by_cases cq : c ∈ q
  · exact ⟨u,p,q ∪ b,w.regroup z cq,zr⟩
  have cp := ((z.cover c).mp w.ca).resolve_right cq
  have cu : c ≠ u := fun eq ↦ cq (eq.symm ▸ z.cb)
  exact ⟨u,p ∪ b,q,(w.regroup z.flip cp).flip,
    zr.imp_right (w.keep_twins z.asub cp (Ne.symm e) cu)⟩
termination_by s.card
decreasing_by exact w.lt

/-- A leaf block can be chosen on a side away from a designated vertex. -/
theorem Good.leaf_split {s : Finset α} {r : α} (hs : Good G s) (big : 2 ≤ s.card) (nc : ¬Complete G s)
    (rs : r ∈ s) : ∃ c a b, Split G s c a b ∧ Complete G a ∧ r ∈ b := by
  obtain ⟨c,a,b,w,rb⟩ := hs.split_right big nc rs
  by_cases ha : Complete G a
  · exact ⟨c,a,b,w,ha,rb⟩
  obtain ⟨u,p,q,z,hp,cq⟩ := Good.leaf_split (w.left_good hs) w.left ha w.ca
  exact ⟨u,p,q ∪ b,w.regroup z cq,hp,mem_union_right _ rb⟩
termination_by s.card
decreasing_by exact w.lt

end Block20
