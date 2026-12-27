import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Finite induced graphs and blocks

The vertex domain is a finite subset of the ambient type. Outside edges are never inspected.
Connectedness is the cut definition, with the empty set allowed only as an auxiliary input.
-/

namespace Block20

open Finset

/-- A symmetric, irreflexive adjacency relation. -/
structure Graph (α : Type) where
  adj : α → α → Prop
  sym : ∀ {u v}, adj u v → adj v u
  irr : ∀ u, ¬ adj u u

variable {α : Type} [DecidableEq α]

def ConstantOn (s : Finset α) (f : α → Prop) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, f u → f v

def Stable (G : Graph α) (s : Finset α) (f : α → Prop) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, G.adj u v → f u → f v

def Conn (G : Graph α) (s : Finset α) : Prop :=
  ∀ f : α → Prop, Stable G s f → ConstantOn s f

def Complete (G : Graph α) (s : Finset α) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.adj u v

def Robust (G : Graph α) (s : Finset α) : Prop :=
  2 ≤ s.card ∧ Conn G s ∧ ∀ u, Conn G (s.erase u)

def Block (G : Graph α) (s a : Finset α) : Prop :=
  a ⊆ s ∧ Robust G a ∧ ∀ b ⊆ s, Robust G b → a ⊆ b → b ⊆ a

def Good (G : Graph α) (s : Finset α) : Prop :=
  Conn G s ∧ ∀ a, Block G s a → Complete G a

open scoped Classical in
noncomputable def blocks (G : Graph α) (s : Finset α) : Finset (Finset α) :=
  s.powerset.filter (Block G s)

open scoped Classical in
noncomputable def sets (G : Graph α) (s : Finset α) : Finset (Finset α) :=
  s.powerset.filter fun a ↦ a.Nonempty ∧ Conn G a

noncomputable def hits (G : Graph α) (s : Finset α) (r : α) : Finset (Finset α) :=
  (sets G s).filter fun a ↦ r ∈ a

noncomputable def N (G : Graph α) (s : Finset α) := (sets G s).card
noncomputable def H (G : Graph α) (s : Finset α) (r : α) := (hits G s r).card
noncomputable def count (G : Graph α) (s : Finset α) := (blocks G s).card

/-- A cut vertex, with all vertices on the separator recorded on both sides. -/
structure Split (G : Graph α) (s : Finset α) (c : α) (a b : Finset α) : Prop where
  cover : ∀ x, x ∈ s ↔ x ∈ a ∨ x ∈ b
  meet : ∀ x, x ∈ a ∧ x ∈ b ↔ x = c
  left : 2 ≤ a.card
  right : 2 ≤ b.card
  sep : ∀ x ∈ a, ∀ y ∈ b, G.adj x y → x = c ∨ y = c

def Twins (G : Graph α) (a : Finset α) (r c : α) : Prop :=
  r ∈ a ∧ c ∈ a ∧ r ≠ c ∧ G.adj r c ∧
    ∀ y ∈ a, y ≠ r → y ≠ c → (G.adj r y ↔ G.adj c y)

end Block20
