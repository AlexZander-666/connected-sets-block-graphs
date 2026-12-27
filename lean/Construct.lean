import Fans

/-! # Realization on any finite support -/
namespace Block20

open Finset

variable {α : Type} [DecidableEq α] {G F : Graph α} {s a b : Finset α} {c r : α}
  {d k i j l : ℕ}

/-- Edges outside the specified vertex set play no role. -/
def Agree (G F : Graph α) (s : Finset α) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, G.adj x y ↔ F.adj x y

omit [DecidableEq α] in
theorem Agree.mono (h : Agree G F s) (asub : a ⊆ s) : Agree G F a :=
  fun x hx y hy ↦ h x (asub hx) y (asub hy)

omit [DecidableEq α] in
theorem Agree.cl (h : Agree G F s) (g : Complete G s) : Complete F s :=
  fun _ hx _ hy ne ↦ (h _ hx _ hy).mp (g _ hx _ hy ne)

omit [DecidableEq α] in
theorem Agree.split (h : Agree G F s) (z : Split G s c a b) : Split F s c a b :=
  ⟨z.cover,z.meet,z.left,z.right,fun x hx y hy he ↦ z.sep x hx y hy
    ((h x (z.asub hx) y (z.bsub hy)).mpr he)⟩

omit [DecidableEq α] in
theorem Tail.change (h : Tail G s r d k) (agr : Agree G F s) : Tail F s r d k := by
  induction h with
  | clique cl rs n => exact .clique (agr.cl cl) rs n
  | edge z cl sz ra rc _ ih =>
    exact .edge (agr.split z) ((agr.mono z.asub).cl cl) sz ra rc (ih (agr.mono z.bsub))

def completeGraph (α : Type) : Graph α :=
  ⟨(· ≠ ·),fun e ↦ e.symm,fun _ ↦ not_not.mpr rfl⟩

def paste (G : Graph α) (a b : Finset α) : Graph α where
  adj x y := (x ∈ a ∧ y ∈ a ∧ x ≠ y) ∨ (x ∈ b ∧ y ∈ b ∧ G.adj x y)
  sym := fun e ↦ e.elim (fun z ↦ .inl ⟨z.2.1,z.1,z.2.2.symm⟩)
    (fun z ↦ .inr ⟨z.2.1,z.1,G.sym z.2.2⟩)
  irr := fun x e ↦ e.elim (fun z ↦ z.2.2 rfl) (fun z ↦ G.irr x z.2.2)

omit [DecidableEq α] in
theorem paste_lemma (G : Graph α) (cover : ∀ x, x ∈ s ↔ x ∈ a ∨ x ∈ b)
    (joint : ∀ x, x ∈ a ∧ x ∈ b ↔ x=c) (sa : 2 ≤ a.card) (sb : 2 ≤ b.card) :
    Split (paste G a b) s c a b ∧ Complete (paste G a b) a ∧ Agree G (paste G a b) b := by
  refine ⟨⟨cover,joint,sa,sb,fun x hx y hy e ↦ e.elim
    (fun p ↦ .inr ((joint y).mp ⟨p.2.1,hy⟩)) (fun p ↦ .inl ((joint x).mp ⟨hx,p.1⟩))⟩,
    fun x hx y hy ne ↦ .inl ⟨hx,hy,ne⟩,fun x hx y hy ↦ ⟨fun e ↦ .inr ⟨hx,hy,e⟩,?_⟩⟩
  exact fun e ↦ e.elim (fun p ↦ False.elim (p.2.2
    (((joint x).mp ⟨p.1,hx⟩).trans ((joint y).mp ⟨p.2.1,hy⟩).symm))) (fun p ↦ p.2.2)

theorem make_tail (rs : r ∈ s) (sz : s.card = d+k+2) : ∃ G, Tail G s r d k := by
  induction k generalizing s r with
  | zero => exact ⟨completeGraph α,.clique (fun _ _ _ _ e ↦ e) rs sz⟩
  | succ k ih =>
    obtain ⟨c,cs,cr⟩ := exists_mem_ne (s:=s) (by omega) r
    have sn : (s.erase r).card=d+k+2 := by have := card_erase_add_one rs; omega
    obtain ⟨F,h⟩ := ih (r:=c) (mem_erase.mpr ⟨cr,cs⟩) sn
    have na : ({r,c} : Finset α).card = 2 := card_pair cr.symm
    have cov : ∀ x, x ∈ s ↔ x ∈ ({r,c} : Finset α) ∨ x ∈ s.erase r := by
      simp only [mem_insert,mem_singleton,mem_erase]; grind
    have meet : ∀ x, x ∈ ({r,c} : Finset α) ∧ x ∈ s.erase r ↔ x=c := by
      simp only [mem_insert,mem_singleton,mem_erase]; grind
    obtain ⟨z,cl,ag⟩ := paste_lemma F cov meet na.ge (by omega)
    exact ⟨_,.edge z cl na (mem_insert_self _ _) cr.symm (h.change ag)⟩


theorem make_ends (sz : s.card = i+j+(l+1)+2) : ∃ G, Ends G s i j l := by
  obtain ⟨a,asub,na⟩ := exists_subset_card_eq (s:=s) (n:=i+2) (by omega)
  obtain ⟨c,ca⟩ := card_pos.mp (by omega : 0 < a.card)
  let b := insert c (s \ a)
  have nb : b.card = j+l+2 := by
    unfold b
    rw [card_insert_of_notMem (by simp [ca]),card_sdiff_of_subset asub]
    omega
  obtain ⟨F,h⟩ := make_tail (mem_insert_self _ _) nb
  have cov : ∀ x, x ∈ s ↔ x ∈ a ∨ x ∈ b := by
    simp only [b,mem_insert,mem_sdiff]
    grind
  have meet : ∀ x, x ∈ a ∧ x ∈ b ↔ x=c := by
    simp only [b,mem_insert,mem_sdiff]
    grind
  obtain ⟨z,cl,ag⟩ := paste_lemma F cov meet (by omega) (by omega)
  exact ⟨_,c,a,b,z,cl,na,h.change ag⟩

theorem make_min (sz : s.card = d+k+2) : ∃ G, Minimum G s d k := by
  cases k with
  | zero => exact ⟨completeGraph α,.one (fun _ _ _ _ e ↦ e) sz⟩
  | succ l =>
    have ⟨bal,sum⟩ := halves d
    obtain ⟨G,e⟩ := make_ends (i:=d/2) (j:=(d+1)/2) (l:=l) (s:=s) (by omega)
    exact ⟨G,Eq.mp (congrArg (fun t ↦ Minimum G s t (l+1)) sum) (.many e bal)⟩

def fanGraph (t : Finset α) (r : α) : Graph α where
  adj x y := x ≠ y ∧ (x=r ∨ y=r ∨ (x ∈ t ∧ y ∈ t))
  sym := fun e ↦ ⟨e.1.symm,e.2.elim (fun p ↦ .inr (.inl p))
    (fun p ↦ p.elim .inl (fun q ↦ .inr (.inr q.symm)))⟩
  irr := fun _ e ↦ e.1 rfl

omit [DecidableEq α] in
theorem make_max (sz : s.card = d+k+2) : ∃ G, Maximum G s d k := by
  obtain ⟨t,ts,nt⟩ := exists_subset_card_eq (s:=s) (n:=d+2) (by omega)
  obtain ⟨r,rt⟩ := card_pos.mp (by omega : 0 < t.card)
  exact ⟨fanGraph t r,r,sz,t,ts,rt,nt,
    fun _ _ _ _ ne ↦ ⟨fun e ↦ e.2,fun e ↦ ⟨ne,e⟩⟩⟩

theorem attained (sz : s.card = d+k+2) :
    (∃ G, Good G s ∧ count G s=k+1 ∧ N G s + (k+1)=roof d k 0 (mid d)) ∧
    (∃ G, Good G s ∧ count G s=k+1 ∧ N G s + 1=cap d k) := by
  obtain ⟨G,h⟩ := make_min sz
  obtain ⟨F,_,q⟩ := make_max sz
  exact ⟨⟨G,h.spec.1,h.spec.2.2⟩,⟨F,q.spec.1,q.spec.2.1,q.spec.2.2.2⟩⟩

end Block20
