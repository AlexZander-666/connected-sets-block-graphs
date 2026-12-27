import Reverse
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Isomorphisms on finite vertex sets -/
namespace Block20
open Finset

variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {G : Graph α} {F : Graph β} {s a b : Finset α} {t p q : Finset β}
  {c r : α} {d u : β} {f g : α → β}

structure Maps (G : Graph α) (s : Finset α) (F : Graph β) (t : Finset β) (f : α → β) :
    Prop where
  on : ∀ x ∈ s, f x ∈ t
  inj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x=y
  onto : ∀ y ∈ t, ∃ x ∈ s, f x=y
  edge : ∀ x ∈ s, ∀ y ∈ s, G.adj x y ↔ F.adj (f x) (f y)

def Iso (G : Graph α) (s : Finset α) (F : Graph β) (t : Finset β) : Prop :=
  ∃ f, Maps G s F t f

def AtRoot (G : Graph α) (s : Finset α) (r : α) (F : Graph β) (t : Finset β)
    (u : β) : Prop := ∃ f, Maps G s F t f ∧ f r = u

theorem Complete.rootIso (hs : Complete G s) (ht : Complete F t)
    (rs : r ∈ s) (ut : u ∈ t) (sz : s.card=t.card) : AtRoot G s r F t u := by
  let e := Finset.equivOfCardEq sz
  let v : ↥s := ⟨r,rs⟩
  let w : ↥t := ⟨u,ut⟩
  let h := e.trans (Equiv.swap (e v) w)
  let f : α → β := fun x ↦ if hx : x ∈ s then (h ⟨x,hx⟩).val else u
  have val (x : α) (hx : x ∈ s) : f x = (h ⟨x,hx⟩).val := dif_pos hx
  have fe (x : α) (hx : x ∈ s) : f x ∈ t := (val x hx).symm ▸ (h ⟨x,hx⟩).property
  have fi (x : α) (hx : x ∈ s) (y : α) (hy : y ∈ s) (eq : f x=f y) : x=y :=
    congrArg Subtype.val (h.injective (Subtype.ext ((val x hx).symm.trans
      (eq.trans (val y hy)))))
  refine ⟨f,⟨fe,fi,?_,?_⟩,?_⟩
  · intro y hy
    let x := h.symm ⟨y,hy⟩
    exact ⟨x.val,x.property,(val x.val x.property).trans
      (congrArg Subtype.val (h.apply_symm_apply ⟨y,hy⟩))⟩
  · intro x hx y hy
    exact ⟨fun adj ↦ ht _ (fe x hx) _ (fe y hy) (fun eq ↦
      G.irr y (fi x hx y hy eq ▸ adj)),fun adj ↦ hs _ hx _ hy (fun eq ↦
      F.irr (f y) (eq ▸ adj))⟩
  · exact (val r rs).trans (congrArg Subtype.val (Equiv.swap_apply_left (e v) w))

def patch (a : Finset α) (f g : α → β) : α → β := fun x ↦ if x ∈ a then f x else g x

omit [DecidableEq β] in
theorem patchL (x : α) (hx : x ∈ a) : patch a f g x = f x := if_pos hx

omit [DecidableEq β] in
theorem patchR (z : Split G s c a b) (eq : f c=g c) (x : α) (hx : x ∈ b) :
    patch a f g x = g x := by
  by_cases ha : x ∈ a
  · rw [patchL x ha,(z.meet x).mp ⟨ha,hx⟩,eq]
  · exact if_neg ha


omit [DecidableEq α] [DecidableEq β] in
theorem Maps.bind (z : Split G s c a b) (v : Split F t d p q)
    (ha : Maps G a F p f) (hb : Maps G b F q f) (fc : f c=d) : Maps G s F t f := by
  have cross (x : α) (xa : x ∈ a) (y : α) (yb : y ∈ b) (e : f x=f y) : x=y := by
    have xd : f x=d := (v.meet (f x)).mp ⟨ha.on x xa,e.symm ▸ hb.on y yb⟩
    exact (ha.inj _ xa _ z.ca (xd.trans fc.symm)).trans
      (hb.inj _ yb _ z.cb (e.symm.trans (xd.trans fc.symm))).symm
  have between (x : α) (xa : x ∈ a) (y : α) (yb : y ∈ b) :
      G.adj x y ↔ F.adj (f x) (f y) := by
    by_cases xc : x=c
    · exact hb.edge _ (xc.symm ▸ z.cb) _ yb
    by_cases yc : y=c
    · exact ha.edge _ xa _ (yc.symm ▸ z.ca)
    exact iff_of_false
      (fun e ↦ (z.sep _ xa _ yb e).elim xc yc)
      (fun e ↦ (v.sep _ (ha.on _ xa) _ (hb.on _ yb) e).elim
        (fun h ↦ xc (ha.inj _ xa _ z.ca (h.trans fc.symm)))
        (fun h ↦ yc (hb.inj _ yb _ z.cb (h.trans fc.symm))))
  refine ⟨fun x hx ↦ (v.cover _).mpr
    (((z.cover _).mp hx).imp (ha.on x) (hb.on x)),?_,?_,?_⟩
  · intro x hx y hy eq
    rcases (z.cover x).mp hx with xa | xb <;> rcases (z.cover y).mp hy with ya | yb
    · exact ha.inj _ xa _ ya eq
    · exact cross _ xa _ yb eq
    · exact (cross _ ya _ xb eq.symm).symm
    · exact hb.inj _ xb _ yb eq
  · intro y hy
    rcases (v.cover y).mp hy with yp | yq
    · obtain ⟨x,hx,e⟩ := ha.onto _ yp
      exact ⟨x,z.asub hx,e⟩
    · obtain ⟨x,hx,e⟩ := hb.onto _ yq
      exact ⟨x,z.bsub hx,e⟩
  · intro x hx y hy
    rcases (z.cover x).mp hx with xa | xb <;> rcases (z.cover y).mp hy with ya | yb
    · exact ha.edge _ xa _ ya
    · exact between _ xa _ yb
    · exact ⟨fun h ↦ F.sym ((between _ ya _ xb).mp (G.sym h)),
        fun h ↦ G.sym ((between _ ya _ xb).mpr (F.sym h))⟩
    · exact hb.edge _ xb _ yb

omit [DecidableEq α] [DecidableEq β] in
theorem Maps.congr (h : Maps G s F t f) (m : ∀ x ∈ s, g x=f x) : Maps G s F t g :=
  ⟨fun x hx ↦ (m x hx).symm ▸ h.on x hx,
   fun x hx y hy e ↦ h.inj x hx y hy ((m x hx).symm.trans (e.trans (m y hy))),
   fun y hy ↦ (h.onto y hy).elim fun x p ↦ ⟨x,p.1,(m x p.1).trans p.2⟩,
   fun x hx y hy ↦ by rw [m x hx,m y hy]; exact h.edge _ hx _ hy⟩

omit [DecidableEq β] in
theorem Maps.glue (z : Split G s c a b) (v : Split F t d p q)
    (ha : Maps G a F p f) (hb : Maps G b F q g) (fc : f c=d) (gc : g c=d) :
    Maps G s F t (patch a f g) :=
  Maps.bind z v (ha.congr patchL) (hb.congr (patchR z (fc.trans gc.symm)))
    ((patchL c z.ca).trans fc)

end Block20
