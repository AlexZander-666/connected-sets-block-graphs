import Sources

/- Joint obligations for any finite support, with both bounds written out. -/
namespace Block20
def Claim : Prop :=
  (∀ {α : Type} [DecidableEq α] {s : Finset α} {n b : ℕ}, s.card = n →
    ((∃ g, Admits g s n b) ↔ 2 ≤ n ∧ 1 ≤ b ∧ b ≤ n-1)) ∧
  (∀ {α : Type} [DecidableEq α] {s : Finset α} {g : SimpleGraph α} {n b : ℕ},
    Admits g s n b →
    let d := n-1-b
    let k := b-1
    let low := 4*2^d + 2*k*(2^(d/2)+2^((d+1)/2)) + (b-1)*(b-2)/2 - b
    let high := 2^(n-1) + 2^(n-b) + b - 2
    low ≤ inducedCount g s ∧ inducedCount g s ≤ high ∧
    (inducedCount g s = low ↔ Minimum (fromSimple g) s d k) ∧
    (inducedCount g s = high ↔ Maximum (fromSimple g) s d k)) ∧
  (∀ {α : Type} [DecidableEq α] {s : Finset α} {n b : ℕ},
    s.card = n → 2 ≤ n → 1 ≤ b → b ≤ n-1 →
      (∃ g, Admits g s n b ∧ inducedCount g s = minValue n b) ∧
      (∃ g, Admits g s n b ∧ inducedCount g s = maxValue n b)) ∧
  (∀ {α β : Type} [DecidableEq α] [DecidableEq β]
      {s : Finset α} {t : Finset β} {n b : ℕ} {g : SimpleGraph α} {f : SimpleGraph β},
    Admits g s n b → Admits f t n b →
    ((inducedCount g s = minValue n b ∧ inducedCount f t = minValue n b) ∨
      (inducedCount g s = maxValue n b ∧ inducedCount f t = maxValue n b)) →
    Nonempty ((g.induce (↑s : Set α)) ≃g (f.induce (↑t : Set β))))

theorem certified : Claim := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact @simple_feasible
  · intro α inst s g n b h
    exact simple_extremes h
  · exact @simple_attained
  · exact @simple_unique
end Block20
