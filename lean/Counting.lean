import Split

/-! # Bijections for connected sets at a single separator -/
namespace Block20
open Finset
variable {α : Type} [DecidableEq α] {G : Graph α} {s a b t : Finset α} {c r : α}

noncomputable def both (G : Graph α) (s : Finset α) (r c : α) : Finset (Finset α) :=
  (hits G s r).filter fun t ↦ c ∈ t

@[simp] theorem mem_both :
    t ∈ both G s r c ↔ t ⊆ s ∧ r ∈ t ∧ c ∈ t ∧ Conn G t := by
  simp only [both, mem_filter, mem_hits]
  tauto

theorem partitionN (G : Graph α) (s : Finset α) (c : α) :
    N G s = H G s c + N G (s.erase c) := by
  have eq : (sets G s).filter (fun t ↦ c ∉ t) = sets G (s.erase c) := by
    ext t
    simp only [mem_filter, mem_sets, subset_erase]
    tauto
  exact (card_filter_add_card_filter_not (s := sets G s) (fun t ↦ c ∈ t)).symm.trans
    (congrArg ((hits G s c).card + ·) (congrArg Finset.card eq))

theorem partitionH (G : Graph α) (s : Finset α) (r c : α) :
    H G s r = (both G s r c).card + H G (s.erase c) r := by
  have eq : (hits G s r).filter (fun t ↦ c ∉ t) = hits G (s.erase c) r := by
    ext t
    simp only [mem_filter, mem_hits, subset_erase]
    tauto
  exact (card_filter_add_card_filter_not (s := hits G s r) (fun t ↦ c ∈ t)).symm.trans
    (congrArg ((both G s r c).card + ·) (congrArg Finset.card eq))

theorem Complete.num (h : Complete G s) : N G s + 1 = 2 ^ s.card := by
  have eq : sets G s = s.powerset.erase ∅ := by
    ext t
    simp only [mem_sets, mem_erase, mem_powerset, nonempty_iff_ne_empty]
    exact ⟨fun a ↦ ⟨a.2.1,a.1⟩, fun a ↦ ⟨a.2,a.1,conn_mono_complete h a.2⟩⟩
  exact (congrArg (fun l : Finset (Finset α) ↦ l.card + 1) eq).trans
    ((card_erase_add_one (mem_powerset.mpr (Finset.empty_subset s))).trans (card_powerset s))

theorem Complete.hit (h : Complete G s) (hr : r ∈ s) :
    H G s r = 2 ^ (s.card - 1) := by
  have rem : Complete G (s.erase r) :=
    fun _ hx _ hy ↦ h _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2
  have i := h.num
  have j := rem.num
  rw [card_erase_of_mem hr] at j
  have e : 2 ^ s.card = 2 ^ (s.card - 1) * 2 := by
    conv => lhs; rw [← card_erase_add_one hr, pow_succ, card_erase_of_mem hr]
  have := partitionN G s r
  omega

namespace Split
variable (w : Split G s c a b)
include w

theorem decomp_both (ra : r ∈ a) :
    (both G s r c).card = (both G a r c).card * H G b c := by
  unfold H
  rw [← card_product]
  refine Finset.card_bij' (fun t _ ↦ (t ∩ a, t ∩ b)) (fun z _ ↦ z.1 ∪ z.2) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ts,rt,ct,con⟩ := mem_both.mp ht
    exact mem_product.mpr ⟨mem_both.mpr ⟨inter_subset_right, mem_inter.mpr ⟨rt,ra⟩,
      mem_inter.mpr ⟨ct,w.ca⟩,w.project ts con⟩, mem_hits.mpr ⟨inter_subset_right,
      mem_inter.mpr ⟨ct,w.cb⟩,w.flip.project ts con⟩⟩
  · intro z hz
    obtain ⟨l,r'⟩ := mem_product.mp hz
    obtain ⟨la,rl,cl,hl⟩ := mem_both.mp l
    obtain ⟨rb,cr,hr⟩ := mem_hits.mp r'
    exact mem_both.mpr ⟨union_subset (la.trans w.asub) (rb.trans w.bsub),
      mem_union_left _ rl, mem_union_left _ cl, conn_glue hl hr cl cr⟩
  · intro t ht
    exact (inter_union_distrib_left t a b).symm.trans
      (by rw [w.union_eq, inter_eq_left.mpr (mem_both.mp ht).1])
  · intro z hz
    obtain ⟨l,r'⟩ := mem_product.mp hz
    obtain ⟨la,rl,cl,hl⟩ := mem_both.mp l
    obtain ⟨rb,cr,hr⟩ := mem_hits.mp r'
    have meet := w.meet
    simp only [Finset.subset_iff] at la rb
    apply Prod.ext <;> ext <;> simp only [mem_union, mem_inter] <;> grind


theorem hit : H G s c = H G a c * H G b c := by
  have diag : ∀ v : Finset α, both G v c c = hits G v c := by
    intro v
    ext t
    simp only [mem_both, mem_hits, and_self_left]
  simpa only [diag, H] using w.decomp_both w.ca

theorem avoids :
    N G (s.erase c) = N G (a.erase c) + N G (b.erase c) := by
  have ss : sets G (s.erase c) = sets G (a.erase c) ∪ sets G (b.erase c) := by
    ext t
    simp only [mem_sets, subset_erase, mem_union]
    exact ⟨fun h ↦ (w.one_side h.1.1 h.1.2 h.2.2).imp
      (fun ta ↦ ⟨⟨ta,h.1.2⟩,h.2⟩) (fun tb ↦ ⟨⟨tb,h.1.2⟩,h.2⟩),
      fun h ↦ h.elim (fun p ↦ ⟨⟨p.1.1.trans w.asub,p.1.2⟩,p.2⟩)
        (fun p ↦ ⟨⟨p.1.1.trans w.bsub,p.1.2⟩,p.2⟩)⟩
  have dis : Disjoint (sets G (a.erase c)) (sets G (b.erase c)) := by
    refine disjoint_left.mpr fun t h k ↦ ?_
    obtain ⟨ha,⟨x,hx⟩,_⟩ := mem_sets.mp h
    have hb := (mem_sets.mp k).1
    have p := mem_erase.mp (ha hx)
    exact p.1 ((w.meet x).mp ⟨p.2,(mem_erase.mp (hb hx)).2⟩)
  exact (congrArg Finset.card ss).trans (card_union_of_disjoint dis)

theorem num : N G s + H G a c + H G b c = N G a + N G b + H G a c * H G b c := by
  have := w.avoids
  rw [partitionN G s c, w.hit, partitionN G a c, partitionN G b c]
  omega

theorem avoid_hit (ra : r ∈ a) (rc : r ≠ c) :
    H G (s.erase c) r = H G (a.erase c) r := by
  suffices eq : hits G (s.erase c) r = hits G (a.erase c) r from congrArg Finset.card eq
  ext t
  simp only [mem_hits, subset_erase]
  exact ⟨fun h ↦ ⟨⟨(w.one_side h.1.1 h.1.2 h.2.2).resolve_right
    (fun tb ↦ rc ((w.meet _).mp ⟨ra,tb h.2.1⟩)), h.1.2⟩,h.2⟩,
    fun h ↦ ⟨⟨h.1.1.trans w.asub,h.1.2⟩,h.2⟩⟩

end Split

namespace Twins
variable (w : Twins G a r c)
include w

omit [DecidableEq α] in
theorem flip : Twins G a c r :=
  ⟨w.2.1,w.1,w.2.2.1.symm,G.sym w.2.2.2.1,fun y hy yc yr ↦
    (w.2.2.2.2 y hy yr yc).symm⟩

theorem add (rt : r ∈ t) (con : Conn G t) : Conn G (insert c t) := by
  intro f hf x hx y hy fx
  have e := con f (fun _ hu _ hv ↦ hf _ (mem_insert_of_mem hu) _ (mem_insert_of_mem hv))
  have ri := mem_insert_of_mem (b := c) rt
  have ci := mem_insert_self c t
  have cr := hf c ci r ri (G.sym w.2.2.2.1)
  have rc := hf r ri c ci w.2.2.2.1
  have fr : f r := (mem_insert.mp hx).elim (fun eq ↦ cr (eq ▸ fx)) (fun h ↦ e x h r rt fx)
  exact (mem_insert.mp hy).elim (fun eq ↦ eq.symm ▸ rc fr) (fun h ↦ e r rt y h fr)

theorem drop (ta : t ⊆ a) (rt : r ∈ t) (con : Conn G t) : Conn G (t.erase c) := by
  intro f hf x hx y hy fx
  let g : α → Prop := fun z ↦ if z = c then f r else f z
  have rr : r ∈ t.erase c := mem_erase.mpr ⟨w.2.2.1,rt⟩
  have key : ∀ i ∈ t, i ≠ c → i ≠ r → G.adj c i → G.adj r i :=
    fun i hi ne nr h ↦ (w.2.2.2.2 i (ta hi) nr ne).mpr h
  have key' : ∀ i ∈ t, i ≠ c → i ≠ r → G.adj i c → G.adj i r :=
    fun i hi ne nr h ↦ G.sym (key i hi ne nr (G.sym h))
  have hg : Stable G t g := by
    unfold Stable at *
    simp only [mem_erase] at hf rr
    unfold g
    grind
  have m := con g hg _ (mem_erase.mp hx).2 _ (mem_erase.mp hy).2
  simpa only [g, if_neg (mem_erase.mp hy).1] using
    m (by simpa only [g, if_neg (mem_erase.mp hx).1] using fx)


theorem toggle : (both G a r c).card = H G (a.erase c) r := by
  refine Finset.card_bij' (fun t _ ↦ t.erase c) (fun t _ ↦ insert c t) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ta,rt,_,h⟩ := mem_both.mp ht
    exact mem_hits.mpr ⟨erase_subset_erase c ta,mem_erase.mpr ⟨w.2.2.1,rt⟩,w.drop ta rt h⟩
  · intro t ht
    obtain ⟨ta,rt,h⟩ := mem_hits.mp ht
    exact mem_both.mpr ⟨insert_subset w.2.1 ((subset_erase.mp ta).1),
      mem_insert_of_mem rt,mem_insert_self _ _,w.add rt h⟩
  · exact fun _ ht ↦ insert_erase (mem_both.mp ht).2.2.1
  · exact fun _ ht ↦ erase_insert (subset_erase.mp (mem_hits.mp ht).1).2

theorem half : H G a c = 2 * (both G a r c).card := by
  have eq : both G a c r = both G a r c := by
    ext t
    simp only [mem_both]
    tauto
  rw [partitionH G a c r, ← w.flip.toggle, eq, two_mul]

end Twins

theorem Split.twin_hit (w : Split G s c a b) (tw : Twins G a r c) :
    2 * H G s r = H G a c * (1 + H G b c) := by
  rw [partitionH G s r c, w.decomp_both tw.1, w.avoid_hit tw.1 tw.2.2.1,
    ← tw.toggle, tw.half]
  ring

end Block20
