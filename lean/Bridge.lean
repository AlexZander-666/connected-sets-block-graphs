import Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Translation to Mathlib induced subgraphs and graph isomorphism -/
namespace Block20
open Finset

variable {α β : Type} {G : Graph α} {F : Graph β} {s a : Finset α} {t : Finset β}

def Graph.simple (G : Graph α) : SimpleGraph α :=
  ⟨G.adj,⟨fun _ _ ↦ G.sym⟩,⟨G.irr⟩⟩

def fromSimple (g : SimpleGraph α) : Graph α :=
  ⟨g.Adj,fun h ↦ h.symm,fun _ ↦ g.irrefl⟩

theorem back_and_forth (g : SimpleGraph α) : (fromSimple g).simple = g := rfl

theorem walk_stable {x y : (↑s : Set α)} (f : α → Prop) (stable : Stable G s f)
    (p : (G.simple.induce (↑s : Set α)).Walk x y) : f x.val → f y.val := by
  induction p with
  | nil => exact id
  | @cons x y z e _ ih => exact fun a ↦ ih (stable _ x.property _ y.property e a)

theorem conn_iff_preconnected (G : Graph α) (s : Finset α) :
    Conn G s ↔ (G.simple.induce (↑s : Set α)).Preconnected := by
  constructor
  · intro h x y
    let L := G.simple.induce (↑s : Set α)
    let f : α → Prop := fun i ↦ ∃ hi : i ∈ s, L.Reachable x ⟨i,hi⟩
    have st : Stable G s f := by
      intro u _ v hv e hu
      obtain ⟨us,reach⟩ := hu
      have uv : L.Adj ⟨u,us⟩ ⟨v,hv⟩ := e
      exact ⟨hv,reach.trans uv.reachable⟩
    have fx : f x.val := ⟨x.property,SimpleGraph.Reachable.refl x⟩
    exact (h f st _ x.property _ y.property fx).elim fun _ q ↦ q
  · intro h f hf x hx y hy
    exact (h ⟨x,hx⟩ ⟨y,hy⟩).elim (walk_stable f hf)

theorem nonempty_connected (G : Graph α) (s : Finset α) :
    s.Nonempty ∧ Conn G s ↔ (G.simple.induce (↑s : Set α)).Connected := by
  rw [conn_iff_preconnected, SimpleGraph.connected_iff, Set.nonempty_coe_sort, coe_nonempty,
    and_comm]

theorem mathlib_predicate :
    a ∈ sets G s ↔ a ⊆ s ∧ (G.simple.induce (↑a : Set α)).Connected := by
  rw [mem_sets,nonempty_connected]

open scoped Classical in
noncomputable def inducedCount (g : SimpleGraph α) (s : Finset α) : ℕ :=
  (s.powerset.filter fun a : Finset α ↦ (g.induce (↑a : Set α)).Connected).card

theorem count_induced (G : Graph α) (s : Finset α) :
    N G s = inducedCount G.simple s := by
  classical
  unfold N inducedCount
  congr 1
  ext a
  rw [mathlib_predicate,mem_filter,mem_powerset]

theorem Iso.mathlib (h : Iso G s F t) :
    Nonempty (SimpleGraph.Iso (G.simple.induce (↑s : Set α)) (F.simple.induce (↑t : Set β))) := by
  obtain ⟨f,hf⟩ := h
  let g : (↑s : Set α) → (↑t : Set β) := fun x ↦ ⟨f x.val,hf.on _ x.property⟩
  have inj : Function.Injective g := fun x y eq ↦
    Subtype.ext (hf.inj _ x.property _ y.property (congrArg Subtype.val eq))
  have sur : Function.Surjective g := by
    intro y
    obtain ⟨x,hx,eq⟩ := hf.onto _ y.property
    exact ⟨⟨x,hx⟩,Subtype.ext eq⟩
  exact ⟨⟨Equiv.ofBijective g ⟨inj,sur⟩,fun {x y} ↦ (hf.edge _ x.property _ y.property).symm⟩⟩


variable [DecidableEq α]

/-- A nontrivial vertex set whose induced graph stays connected after deleting any
single vertex. At order two this permits precisely the single edge. -/
def NoCut (g : SimpleGraph α) (a : Finset α) : Prop :=
  2 ≤ a.card ∧ (g.induce (↑a : Set α)).Connected ∧
    ∀ r ∈ a, (g.induce (↑(a.erase r) : Set α)).Connected

theorem robust_iff (G : Graph α) (a : Finset α) :
    Robust G a ↔ NoCut G.simple a := by
  constructor
  · rintro ⟨big,con,del⟩
    refine ⟨big,(nonempty_connected G a).mp ⟨card_pos.mp (by omega),con⟩,?_⟩
    intro r hr
    have := card_erase_add_one hr
    exact (nonempty_connected _ _).mp ⟨card_pos.mp (by omega),del r⟩
  · rintro ⟨big,con,del⟩
    have base := ((nonempty_connected _ _).mpr con).2
    refine ⟨big,base,fun r ↦ ?_⟩
    by_cases hr : r ∈ a
    · exact ((nonempty_connected _ _).mpr (del r hr)).2
    · rwa [erase_eq_of_notMem hr]

def MaximalBlock (g : SimpleGraph α) (s a : Finset α) : Prop :=
  a ⊆ s ∧ NoCut g a ∧ ∀ b ⊆ s, NoCut g b → a ⊆ b → b ⊆ a

theorem block_iff_mathlib (G : Graph α) (s a : Finset α) :
    a ∈ blocks G s ↔ MaximalBlock G.simple s a := by
  simp only [mem_blocks, Block, MaximalBlock, robust_iff]

open scoped Classical in
noncomputable def numBlocks (g : SimpleGraph α) (s : Finset α) :=
  (s.powerset.filter (MaximalBlock g s)).card

theorem count_blocks (G : Graph α) (s : Finset α) : count G s=numBlocks G.simple s := by
  classical
  unfold count numBlocks
  apply congrArg Finset.card
  ext a
  rw [block_iff_mathlib, mem_filter, mem_powerset]
  exact ⟨fun h ↦ ⟨h.1,h⟩,fun h ↦ h.2⟩

/-- Original domain, expressed entirely with Mathlib's connected induced graphs. -/
def Admits (g : SimpleGraph α) (s : Finset α) (n b : ℕ) : Prop :=
  s.card=n ∧ 2 ≤ n ∧ (g.induce (↑s : Set α)).Connected ∧
    (∀ a, MaximalBlock g s a → ∀ x ∈ a, ∀ y ∈ a, x ≠ y → g.Adj x y) ∧
    numBlocks g s=b

theorem domain_mathlib (G : Graph α) (s : Finset α) (n b : ℕ) :
    Domain G s n b ↔ Admits G.simple s n b := by
  unfold Domain Good Admits Complete
  rw [count_blocks, ← nonempty_connected]
  simp only [Graph.simple, Block, MaximalBlock, robust_iff]
  constructor
  · rintro ⟨sz,big,⟨con,h⟩,m⟩
    exact ⟨sz,big,⟨card_pos.mp (by omega),con⟩,h,m⟩
  · rintro ⟨sz,big,⟨_,con⟩,h,m⟩
    exact ⟨sz,big,⟨con,h⟩,m⟩

theorem simple_extremes {g : SimpleGraph α} {n b : ℕ} (h : Admits g s n b) :
    minValue n b ≤ inducedCount g s ∧ inducedCount g s ≤ maxValue n b ∧
    (inducedCount g s = minValue n b ↔ Minimum (fromSimple g) s (n-1-b) (b-1)) ∧
    (inducedCount g s = maxValue n b ↔ Maximum (fromSimple g) s (n-1-b) (b-1)) := by
  have target := ((domain_mathlib (fromSimple g) s n b).mpr h).extremes
  rw [count_induced,back_and_forth] at target
  exact target

end Block20
