import Switch

/-! # Actual root interfaces and lossless source recovery -/
namespace Block20

open Finset
noncomputable section

variable {α : Type} [DecidableEq α] {G : Graph α} {s a b : Finset α} {c r : α}
  {d k i j l t : ℕ} {w : ℝ}

theorem one_hit (G : Graph α) (rs : r ∈ s) : 1 ≤ H G s r := by
  have hn : Conn G {r} := conn_mono_complete (s:={r})
    (by simp [Complete]) (Subset.refl _)
  exact card_pos.mpr ⟨{r},mem_hits.mpr ⟨singleton_subset_iff.mpr rs,mem_singleton_self _,hn⟩⟩

theorem unit_profile (G : Graph α) (r : α) :
    N G {r}=1 ∧ H G {r} r=1 ∧ count G {r}=0 := by
  have cl : Complete G {r} := by simp [Complete]
  have hh := cl.hit (mem_singleton_self r)
  have nn := cl.num
  have hz : blocks G {r} = ∅ := by
    refine eq_empty_of_forall_notMem fun t ht ↦ ?_
    have p := mem_blocks.mp ht
    have := (p.2.1.1.trans (card_le_card p.1))
    simp at this
  simp only [card_singleton] at nn hh
  exact ⟨by omega,hh,by rw [count,hz,card_empty]⟩

/-- The actual excess weight at an attachment is the number of external root sets minus one. -/
theorem Split.external (z : Split G s c a b) :
    N G s + H G b c = N G b + (N G a + (H G b c-1)*H G a c) := by
  have e : H G b c-1+1=H G b c := Nat.sub_add_cancel (one_hit G z.cb)
  have v := congrArg (fun u ↦ u * H G a c) e
  rw [Nat.add_mul,one_mul,mul_comm (H G b c)] at v
  have := z.num
  omega

theorem Split.replace {β : Type} [DecidableEq β] {F : Graph β}
    {s' a' b' : Finset β} {c' : β} (z : Split G s c a b) (z' : Split F s' c' a' b')
    (sameH : H G b c=H F b' c') (sameN : N G b=N F b') :
    N G s ≤ N F s' ↔
      N G a+(H G b c-1)*H G a c ≤ N F a'+(H G b c-1)*H F a' c' := by
  have lhs := z.external
  have rhs := z'.external
  rw [← sameH,← sameN] at rhs
  omega

/-- Every retained cut is realized, including either of two consecutive optimal cuts. -/
theorem realize_oriented (sz : s.card = i+j+(l+1)+2) :
    ∃ G r, Oriented G s r i j l := by
  obtain ⟨G,c,a,b,z,cl,na,tail⟩ := make_ends sz
  obtain ⟨r,ra,ne⟩ := exists_mem_ne z.left c
  exact ⟨G,r,c,a,b,z,cl,na,ra,ne,tail⟩

theorem selected_cut (hw : 0 ≤ w) (size : d < 2^t) (h : i ∈ choices d w t) :
    line d w i = line d w (locate d w t 0 d) := by
  obtain ⟨p,hp⟩ := first_exists hw d
  have hi := (choices_complete size hw i).mp h
  rw [hp.locate_eq hw t 0 d (Nat.zero_le _) hp.1 (by simpa)]
  exact (hp.ties hw hi.1).mpr ((hp.test hw hi.1).mp hi.2)


def bestCost (d : ℕ) (w : ℝ) (t : ℕ) := line d w (locate d w t 0 d)

theorem best_valid (hw : 0 ≤ w) (size : d < 2^t) :
    validCost d w (bestCost d w t) := by
  obtain ⟨p,hp⟩ := first_exists hw d
  unfold bestCost
  rw [hp.locate_eq hw t 0 d (Nat.zero_le _) hp.1 (by simpa)]
  exact hp.minimizes hw

omit [DecidableEq α] in
theorem tight_iff_source (hw : 0 ≤ w) (size : d < 2^t) :
    BestRoot G s r d (l+1) w (bestCost d w t) ↔
      ∃ i ∈ choices d w t, Oriented G s r i (d-i) l := by
  refine ⟨fun h ↦ ?_,?_⟩
  · rcases h with ⟨e,_⟩ | ⟨p,q,j,rfl,el,ori,cost⟩
    · omega
    have eq := Nat.succ.inj el
    subst j
    have eq' : line (p+q) w p = bestCost (p+q) w t := by
      unfold line
      rw [Nat.add_sub_cancel_left]
      exact cost
    exact ⟨p,(choices_complete size hw p).mpr ⟨by omega,
      eq'.symm ▸ best_valid hw size⟩,by rw [Nat.add_sub_cancel_left]; exact ori⟩
  · rintro ⟨p,hp,ori⟩
    exact .inr ⟨p,d-p,l,(Nat.add_sub_of_le ((choices_complete size hw p).mp hp).1).symm,
      rfl,ori,selected_cut hw size hp⟩

theorem envelope_all (hs : Good G s) (rs : r ∈ s)
    (sz : s.card=d+(l+1)+2) (bc : count G s=l+1+1) (hw : 0 < w) (size : d < 2^t) :
    0 ≤ gap d (l+1) (N G s) (H G s r) w (bestCost d w t) ∧
    (gap d (l+1) (N G s) (H G s r) w (bestCost d w t)=0 ↔
      ∃ i ∈ choices d w t, Oriented G s r i (d-i) l) ∧
    0 ≤ gapUp d (l+1) (N G s) (H G s r) w ∧
    (gapUp d (l+1) (N G s) (H G s r) w=0 ↔ Fan G s r d (l+1)) := by
  have prof := hs.profile rs sz bc
  have b := hs.lower_weights rs prof hw (best_valid hw.le size)
  exact ⟨b.1,b.2.trans (tight_iff_source hw.le size),hs.upper_weights rs prof hw⟩

theorem recover_each (sz : s.card=d+(l+1)+2) (hw : 0 < w) (size : d < 2^t)
    (hp : i ∈ choices d w t) :
    ∃ G r, Good G s ∧ count G s=l+1+1 ∧ r ∈ s ∧ Oriented G s r i (d-i) l ∧
      gap d (l+1) (N G s) (H G s r) w (bestCost d w t)=0 := by
  have hi := ((choices_complete size hw.le i).mp hp).1
  obtain ⟨G,r,h⟩ := realize_oriented (i:=i) (j:=d-i) (l:=l) (s:=s) (by omega)
  have z := h.ends.spec
  have rs : r ∈ s := by
    obtain ⟨_,_,_,sp,_,_,ra,_⟩ := h
    exact sp.asub ra
  exact ⟨G,r,z.1,z.2.2.1,rs,h,
    ((envelope_all z.1 rs sz z.2.2.1 hw size).2.1).mpr ⟨i,hp,h⟩⟩

end
end Block20
