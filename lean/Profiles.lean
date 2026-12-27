import Counting
import Balance

/-! # From all block graphs to the bounds, by a single vertex separator -/

namespace Block20

open Finset

variable {α : Type} [DecidableEq α] {G : Graph α} {s a b : Finset α} {c r : α}
  {d k i j l : ℕ}

/-- A path of k bridges from the root ending at a clique of order d+2. -/
inductive Tail (G : Graph α) : Finset α → α → ℕ → ℕ → Prop
  | clique {s : Finset α} {r : α} {d : ℕ} (comp : Complete G s) (rs : r ∈ s) (size : s.card = d+2) :
      Tail G s r d 0
  | edge {s a b : Finset α} {r c : α} {d k : ℕ} (cut : Split G s c a b) (comp : Complete G a)
      (two : a.card = 2) (ra : r ∈ a) (rc : r ≠ c) (next : Tail G b c d k) :
      Tail G s r d (k+1)

/-- Exact domain, inequalities, and the tight lower root profile. -/
structure Profile (G : Graph α) (s : Finset α) (r : α) (d k : ℕ) : Prop where
  size : s.card = d+k+2
  blocks : count G s = k+1
  lo : floorH d k ≤ H G s r
  hi : H G s r ≤ peakH d k
  bottom : Low d k (N G s) (H G s r)
  top : N G s + 1 ≤ cap d k
  rigid : H G s r = floorH d k → Tail G s r d k

theorem Complete.profile (ha : Complete G s) (rs : r ∈ s) (sz : s.card = d+2) :
    Profile G s r d 0 := by
  have num := ha.num
  have ht := ha.hit rs
  rw [sz, pow_succ, pow_succ] at num
  rw [sz, show d+2-1 = d+1 by omega, pow_succ] at ht
  refine ⟨sz,ha.single (by omega),?_,?_,?_,?_,fun _ ↦ .clique ha rs sz⟩
  · unfold floorH; omega
  · unfold peakH; rw [Nat.add_zero, pow_succ]; omega
  · intro w m _
    unfold roof
    rw [ht, tri]
    simp only [zero_mul, Nat.add_zero, Nat.zero_add]
    nlinarith
  · unfold cap floorH peakH
    rw [Nat.add_zero, pow_succ]
    omega

theorem upper_h (G : Graph α) (rs : r ∈ s) (sz : s.card = d+k+2) :
    H G s r ≤ peakH d k := by
  let g : Graph α := ⟨(· ≠ ·),fun h ↦ h.symm,fun _ ↦ not_not.mpr rfl⟩
  have hg : Complete g s := fun _ _ _ _ e ↦ e
  have ss : hits G s r ⊆ hits g s r := fun _ h ↦
    mem_hits.mpr ⟨(mem_hits.mp h).1,(mem_hits.mp h).2.1,
      conn_mono_complete hg (mem_hits.mp h).1⟩
  have h := card_le_card ss
  change H G s r ≤ H g s r at h
  rw [hg.hit rs,sz,show d+k+2-1 = d+k+1 by omega] at h
  exact h

theorem Profile.at_least (h : Profile G s r d k) : 2 ≤ H G s r := (flor d k).trans h.lo

theorem Profile.excess (h : Profile G s r d k) :
    ∃ u, k ≤ u ∧ H G s r = 2*2^d + u :=
  ⟨H G s r - 2*2^d, by have := h.lo; unfold floorH at *; omega,
    by have := h.lo; unfold floorH at *; omega⟩


theorem Good.two (hs : Good G s) (h : s.card = 2) : Complete G s := by
  by_contra nc
  obtain ⟨c,a,b,w⟩ := hs.split h.ge nc
  have := w.size
  have := w.left
  have := w.right
  omega

theorem Split.domain (z : Split G s c a b) (p : Profile G a c i k)
    (q : Profile G b c j l) :
    s.card = i+j+(k+l+1)+2 ∧ count G s = k+l+1+1 := by
  have := z.size
  have := p.size
  have := q.size
  have := z.blocks_sum
  have := p.blocks
  have := q.blocks
  omega

theorem Split.profile (z : Split G s c a b) (ga : Good G a) (p : Profile G a c i k)
    (q : Profile G b c j l) (rt : r=c ∨ Twins G a r c) :
    Profile G s r (i+j) (k+l+1) := by
  have ds := z.domain p q
  have rs : r ∈ s := rt.elim (fun e ↦ e.symm ▸ z.cs) (fun tw ↦ z.asub tw.1)
  have ub := upper_combine p.at_least q.at_least p.hi q.hi p.top q.top z.num
  obtain ⟨u,ku,eu⟩ := p.excess
  obtain ⟨v,lv,ev⟩ := q.excess
  have strict (e : r=c) : pivot i j u v < H G s r := by
    rw [e,z.hit,eu,ev]
    exact root_strict i j u v
  have eq (tw : Twins G a r c) : 2 * H G s r = 2 * pivot i j u v + u*(1+v) :=
    twin_slack (by rw [z.twin_hit tw,eu,ev])
  have ph : pivot i j u v ≤ H G s r :=
    rt.elim (fun e ↦ (strict e).le) (fun tw ↦ by have := eq tw; omega)
  have base := pivot_base (i := i) (j := j) ku lv
  refine ⟨ds.1,ds.2,base.1.trans ph,upper_h G rs ds.1,?_,ub.1,?_⟩
  · intro w m adm
    have h₁ := p.bottom
    have h₂ := q.bottom
    have num := z.num
    rw [eu] at h₁
    rw [ev] at h₂
    rw [eu,ev] at num
    exact (lower_combine ku lv h₁ h₂ num ph adm).1
  · intro tight
    have eqp := le_antisymm ph (tight.le.trans base.1)
    obtain ⟨hi,hk,hl⟩ := base.2 (eqp.trans tight)
    have tw := rt.resolve_left (fun e ↦ (strict e).ne eqp)
    have hn := eq tw
    rw [← eqp] at hn
    have hu : u = 0 :=
      (mul_eq_zero.mp (by omega : u*(1+v)=0)).resolve_right (by omega)
    have kz := hk.symm.trans hu
    subst i
    clear hk
    subst k
    have sz : a.card = 2 := p.size
    have hb : H G b c = floorH j l := by rw [ev,hl]; rfl
    rw [Nat.zero_add, Nat.zero_add]
    exact Tail.edge z (ga.two sz) sz tw.1 tw.2.2.1 (q.rigid hb)


theorem Good.profiles {s : Finset α} {r : α} (hs : Good G s) (big : 2 ≤ s.card)
    (rs : r ∈ s) : ∃ d k, Profile G s r d k := by
  by_cases h : Complete G s
  · exact ⟨s.card-2,0,h.profile rs (by omega)⟩
  obtain ⟨c,a,b,z,hr⟩ := hs.root_split big h rs
  obtain ⟨i,k,p⟩ := Good.profiles (z.left_good hs) z.left z.ca
  obtain ⟨j,l,q⟩ := Good.profiles (z.flip.left_good hs) z.right z.cb
  exact ⟨i+j,k+l+1,z.profile (z.left_good hs) p q hr⟩
termination_by s.card
decreasing_by
  · exact z.lt
  · exact z.flip.lt

theorem Good.profile (hs : Good G s) (rs : r ∈ s)
    (size : s.card=d+k+2) (bc : count G s=k+1) : Profile G s r d k := by
  obtain ⟨i,l,p⟩ := hs.profiles (by omega) rs
  have := p.size
  have := p.blocks
  have eq : i=d := by omega
  have eq' : l=k := by omega
  exact eq ▸ eq' ▸ p

theorem Good.domain (hs : Good G s) (big : 2 ≤ s.card) :
    1 ≤ count G s ∧ count G s ≤ s.card-1 := by
  obtain ⟨r,rs⟩ := card_pos.mp (by omega : 0 < s.card)
  obtain ⟨i,l,p⟩ := hs.profiles big rs
  have := p.size
  have := p.blocks
  omega

theorem Good.bounds (hs : Good G s) (size : s.card=d+k+2) (bc : count G s=k+1) :
    roof d k 0 (mid d) ≤ N G s + (k+1) ∧ N G s + 1 ≤ cap d k := by
  obtain ⟨r,rs⟩ := card_pos.mp (by omega : 0 < s.card)
  have p := hs.profile rs size bc
  simpa only [zero_mul, Nat.add_zero] using And.intro (p.bottom 0 (mid d) (mid_adm d)) p.top

end Block20
