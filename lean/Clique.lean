import Endpoint

/-! # Three disjoint classes at a clique, with arbitrarily decorated children -/
namespace Block20
open Finset

variable {α : Type} [DecidableEq α] {G : Graph α} {s a b K R : Finset α} {r c : α}
  {P T : ℕ}

/-- K is the clique, R its vertices not yet used as attachments.
P is the product of (1 + rooted count) over occupied slots.
T adds the counts avoiding the respective roots. -/
inductive Slots (G : Graph α) (K : Finset α) :
    Finset α → Finset α → ℕ → ℕ → Prop
  | bare (cl : Complete G K) (big : 2 ≤ K.card) : Slots G K K K 1 0
  | join {s a b R : Finset α} {c : α} {P T : ℕ} (z : Split G s c a b)
      (cr : c ∈ R) (old : Slots G K a R P T) (good : Good G b) :
      Slots G K s (R.erase c) (P*(1+H G b c)) (T+N G (b.erase c))

theorem Slots.nested (h : Slots G K s R P T) : R ⊆ K ∧ K ⊆ s := by
  induction h with
  | bare => exact ⟨Subset.refl _,Subset.refl _⟩
  | join z _ _ _ ih => exact ⟨(erase_subset _ _).trans ih.1, ih.2.trans z.asub⟩

theorem Slots.twins (h : Slots G K s R P T) (rr : r ∈ R) (cr : c ∈ R)
    (ne : r ≠ c) : Twins G s r c := by
  induction h with
  | bare cl _ => exact cl.twins rr cr ne
  | @join s a b R u P T z ur old _ ih =>
    have x := mem_erase.mp rr
    have y := mem_erase.mp cr
    have h := z.keep_twins (Subset.refl a) z.ca x.1.symm y.1.symm (ih x.2 y.2)
    rwa [z.union_eq] at h

theorem Slots.good (h : Slots G K s R P T) : Good G s ∧ Block G s K := by
  induction h with
  | bare cl big => exact ⟨cl.good,Subset.refl _,cl.robust big,fun _ sub _ _ ↦ sub⟩
  | join z _ _ gb ih => exact ⟨z.good ih.1 gb,z.lift_block ih.2⟩

theorem Slots.hit (h : Slots G K s R P T) (rr : r ∈ R) :
    H G s r = 2^(R.card-1)*P := by
  induction h generalizing r with
  | bare cl _ => rw [cl.hit rr,mul_one]
  | @join s a b R u P T z ur old _ ih =>
    have x := mem_erase.mp rr
    have e := z.twin_hit (old.twins x.2 ur x.1)
    have big : 1 < R.card := one_lt_card.mpr ⟨r,x.2,u,ur,x.1⟩
    rw [ih ur,show R.card-1=(R.erase u).card-1+1 by
      have := card_erase_add_one ur; omega,pow_succ] at e
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    rw [e]
    ring


theorem off_split (z : Split G s c a b) (ka : K ⊆ a) (ck : c ∈ K) :
    N G (s \ K) = N G (a \ K) + N G (b.erase c) := by
  have eq : sets G (s \ K) = sets G (a \ K) ∪ sets G (b.erase c) := by
    ext t
    simp only [mem_sets,mem_union,subset_erase]
    constructor
    · rintro ⟨sub,ne,con⟩
      have ct : c ∉ t := fun h ↦ (mem_sdiff.mp (sub h)).2 ck
      have ts : t ⊆ s := fun _ hx ↦ (mem_sdiff.mp (sub hx)).1
      exact (z.one_side ts ct con).imp
        (fun ta ↦ ⟨fun _ hx ↦ mem_sdiff.mpr ⟨ta hx,(mem_sdiff.mp (sub hx)).2⟩,ne,con⟩)
        (fun tb ↦ ⟨⟨tb,ct⟩,ne,con⟩)
    · rintro (⟨ta,ne,con⟩ | ⟨⟨tb,ct⟩,ne,con⟩)
      · exact ⟨fun _ hx ↦ mem_sdiff.mpr
          ⟨z.asub (mem_sdiff.mp (ta hx)).1,(mem_sdiff.mp (ta hx)).2⟩,ne,con⟩
      · exact ⟨fun x hx ↦ mem_sdiff.mpr ⟨z.bsub (tb hx),
          fun xk ↦ ct (((z.meet x).mp ⟨ka xk,tb hx⟩) ▸ hx)⟩,ne,con⟩
  have dis : Disjoint (sets G (a \ K)) (sets G (b.erase c)) := by
    refine disjoint_left.mpr fun t l r ↦ ?_
    obtain ⟨ta,⟨x,hx⟩,_⟩ := mem_sets.mp l
    have h := mem_erase.mp ((mem_sets.mp r).1 hx)
    exact h.1 ((z.meet x).mp ⟨(mem_sdiff.mp (ta hx)).1,h.2⟩)
  exact (congrArg Finset.card eq).trans (card_union_of_disjoint dis)

theorem Slots.outside (h : Slots G K s R P T) : N G (s \ K) = T := by
  induction h with
  | bare =>
    have e : sets G ∅=∅ := eq_empty_of_forall_notMem fun _ hx ↦ by
      obtain ⟨sub,⟨x,hx⟩,_⟩ := mem_sets.mp hx
      exact notMem_empty x (sub hx)
    rw [sdiff_self]
    change (sets G ∅).card=0
    rw [e,card_empty]
  | join z cr old _ ih => rw [off_split z old.nested.2 (old.nested.1 cr),ih]

theorem Slots.total (h : Slots G K s R P T) (rr : r ∈ R) :
    N G s + 1=2*H G s r+T := by
  induction h generalizing r with
  | bare cl _ =>
    have e : 2^K.card = (2:ℕ)^(K.card-1)*2 := by
      conv => lhs; rw [← card_erase_add_one rr, pow_succ,card_erase_of_mem rr]
    rw [cl.num,cl.hit rr,e]; ring
  | @join s a b R c P T z cr old _ ih =>
    have x := mem_erase.mp rr
    have n := z.num
    have ht := z.twin_hit (old.twins x.2 cr x.1)
    have pa := ih cr
    have nb := partitionN G b c
    rw [ht]
    nlinarith

/-- The middle class consists of sets missing the parent but still meeting K. -/
noncomputable def middle (G : Graph α) (s K : Finset α) (r : α) :=
  (sets G (s.erase r)).filter fun t ↦ ¬ t ⊆ (s \ K)

theorem middle_part (G : Graph α) (kr : r ∈ K) (s : Finset α) :
    (middle G s K r).card + N G (s \ K) = N G (s.erase r) := by
  have eq : (sets G (s.erase r)).filter (fun t ↦ t ⊆ s \ K) = sets G (s \ K) := by
    ext t
    simp only [mem_filter,mem_sets]
    have ss : s \ K ⊆ s.erase r := fun x hx ↦ mem_erase.mpr
      ⟨fun e ↦ (mem_sdiff.mp hx).2 (e.symm ▸ kr),(mem_sdiff.mp hx).1⟩
    exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨h.1.trans ss,h.2⟩,h.1⟩⟩
  have h := card_filter_add_card_filter_not (s:=sets G (s.erase r)) (fun t ↦ t ⊆ s \ K)
  rw [eq,Nat.add_comm] at h
  exact h

theorem Slots.partition (h : Slots G K s R P T) (rr : r ∈ R) :
    H G s r=2^(R.card-1)*P ∧ (middle G s K r).card+1=H G s r ∧ N G (s \ K)=T := by
  have m := middle_part G (h.nested.1 rr) s
  have n := partitionN G s r
  have := h.total rr
  have := h.outside
  exact ⟨h.hit rr,by omega,h.outside⟩

end Block20
