import Iso

/-! # Removing the root and quotienting the extremal outputs by isomorphism -/
namespace Block20
open Finset

variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {G : Graph α} {F : Graph β} {s a b : Finset α} {t p q : Finset β}
  {c r : α} {u : β} {d k i j l : ℕ}

theorem Tail.iso (a₁ : Tail G s r d k) (b₁ : Tail F t u d k) :
    AtRoot G s r F t u := by
  induction a₁ generalizing t u with
  | clique cl rs n =>
    cases b₁ with
    | clique ct ut m => exact cl.rootIso ct rs ut (n.trans m.symm)
  | @edge s a b r c d k z cl na ra rc _ ih =>
    cases b₁ with
    | @edge _ p q _ v _ _ w cp np up uv hq =>
      obtain ⟨f,hf,fc⟩ := cl.rootIso cp z.ca w.ca (na.trans np.symm)
      obtain ⟨g,hg,gc⟩ := ih hq
      have ne : f r ≠ v := fun e ↦ rc (hf.inj _ ra _ z.ca (e.trans fc.symm))
      have ru := (at_center np up (hf.on _ ra) w.ca ne).resolve_right uv.symm
      exact ⟨_,Maps.glue z w hf hg fc gc,(patchL r ra).trans ru⟩

theorem Ends.iso (a₁ : Ends G s i j l) (b₁ : Ends F t i j l) : Iso G s F t := by
  obtain ⟨x,a,b,z,cl,na,hb⟩ := a₁
  obtain ⟨y,p,q,w,cp,np,hq⟩ := b₁
  obtain ⟨f,hf,fc⟩ := cl.rootIso cp z.ca w.ca (na.trans np.symm)
  obtain ⟨g,hg,gc⟩ := hb.iso hq
  exact ⟨_,Maps.glue z w hf hg fc gc⟩

theorem Fan.iso (a₁ : Fan G s r d k) (b₁ : Fan F t u d k) :
    AtRoot G s r F t u := by
  induction k generalizing s t with
  | zero =>
    have ha := a₁.spec
    have hb := b₁.spec
    have hs := a₁.1
    have ht := b₁.1
    exact (ha.1.of_count_one (by omega) ha.2.1).rootIso
      (hb.1.of_count_one (by omega) hb.2.1) a₁.center b₁.center (hs.trans ht.symm)
  | succ k ih =>
    obtain ⟨a,b,z,cl,na,hb⟩ := a₁.peel
    obtain ⟨p,q,w,cp,np,hq⟩ := b₁.peel
    obtain ⟨f,hf,fc⟩ := cl.rootIso cp z.ca w.ca (na.trans np.symm)
    obtain ⟨g,hg,gc⟩ := ih hb hq
    exact ⟨_,Maps.glue z w hf hg fc gc,(patchL r z.ca).trans fc⟩

theorem Maximum.unique (a₁ : Maximum G s d k) (b₁ : Maximum F t d k) : Iso G s F t := by
  obtain ⟨_,a₂⟩ := a₁
  obtain ⟨_,b₂⟩ := b₁
  obtain ⟨f,hf,_⟩ := a₂.iso b₂
  exact ⟨f,hf⟩


omit [DecidableEq α] in
theorem Minimum.view (h : Minimum G s d k) :
    (k=0 ∧ Complete G s ∧ s.card=d+2) ∨
    ∃ i j l, d=i+j ∧ k=l+1 ∧ Ends G s i j l ∧ Balanced i j := by
  cases h with
  | one comp size => exact .inl ⟨rfl,comp,size⟩
  | many e bal => exact .inr ⟨_,_,_,rfl,rfl,e,bal⟩

theorem Minimum.unique (a₁ : Minimum G s d k) (b₁ : Minimum F t d k) :
    Iso G s F t := by
  rcases a₁.view with ⟨ka,cs,ns⟩ | ⟨i,j,l,ds,ks,e,ab⟩ <;>
    rcases b₁.view with ⟨kb,ct,nt⟩ | ⟨p,q,v,dt,kt,h,cd⟩
  · obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < s.card)
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < t.card)
    obtain ⟨f,hf,_⟩ := cs.rootIso ct hx hy (ns.trans nt.symm)
    exact ⟨f,hf⟩
  · omega
  · omega
  · have el : v=l := by omega
    subst v
    rcases near_pair ab cd (dt.symm.trans ds) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact e.iso h
    · exact e.rev.iso h

end Block20
