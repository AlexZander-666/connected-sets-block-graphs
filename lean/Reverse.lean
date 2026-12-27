import Construct

/-! # Moving the joint along the path, and reversal -/
namespace Block20
open Finset

variable {α : Type} [DecidableEq α] {G : Graph α} {s a b p : Finset α} {c r : α}
  {d k i j l : ℕ}

theorem Split.restrict (z : Split G s c a b) (pa : p ⊆ a) (cp : c ∈ p)
    (size : 2 ≤ p.card) : Split G (p ∪ b) c p b :=
  ⟨fun _ ↦ mem_union, fun x ↦
    ⟨fun q ↦ (z.meet x).mp ⟨pa q.1,q.2⟩,
     fun e ↦ e.symm ▸ (show c ∈ p ∧ c ∈ b from ⟨cp,z.cb⟩)⟩,
   size,z.right,fun _ hx _ hy ↦ z.sep _ (pa hx) _ hy⟩

theorem arms_to_ends (z : Split G s c a b) (pa : Tail G a c i k) (pb : Tail G b c j l) :
    Ends G s i j (k+l) := by
  induction pa generalizing s b l with
  | clique comp _ size =>
    rw [Nat.zero_add]
    exact ⟨_,_,_,z,comp,size,pb⟩
  | @edge _ u v x y d k w comp two xu xy _ ih =>
    have mid := z.restrict w.asub xu w.left
    have along := Tail.edge mid comp two w.ca xy.symm pb
    have cut := z.regroup w.flip xu
    rw [show k+1+l=k+(l+1) by omega]
    exact ih cut along

theorem Ends.rev (e : Ends G s i j l) : Ends G s j i l := by
  obtain ⟨c,a,b,z,cl,na,h⟩ := e
  exact arms_to_ends z.flip h (.clique cl z.ca na)

end Block20
