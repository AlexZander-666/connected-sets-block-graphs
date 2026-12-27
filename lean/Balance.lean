import Upper

/-! # Minimizing the remaining one-dimensional cut cost -/
namespace Block20

def Balanced (a b : ℕ) := a ≤ b+1 ∧ b ≤ a+1

theorem near_pair {a b i j : ℕ} (bal : Balanced a b) (bij : Balanced i j)
    (eq : i+j=a+b) : (i=a ∧ j=b) ∨ (i=b ∧ j=a) := by
  unfold Balanced at *
  omega

theorem balanced_min {a b i j : ℕ} (bal : Balanced a b) (eq : i+j=a+b) :
    2^a + 2^b ≤ 2^i + 2^j ∧ (2^a + 2^b = 2^i + 2^j → Balanced i j) := by
  have reduce : Balanced i j → 2^a + 2^b ≤ 2^i + 2^j ∧
      (2^a + 2^b = 2^i + 2^j → Balanced i j) := fun h ↦ by
    have := near_pair bal h eq
    rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨by omega, fun _ ↦ h⟩
  by_cases easy : i+j ≤ 1
  · exact reduce (by unfold Balanced; omega)
  have ab : 1 ≤ a ∧ 1 ≤ b := by unfold Balanced at bal; omega
  have strict : 2^a + 2^b < 2^(i+j) + 1 := by
    rw [eq, pow_add]
    have h := upper_d a b
    omega
  cases i with
  | zero => simp only [zero_add] at strict; simp only [pow_zero]; omega
  | succ i =>
    cases j with
    | zero => simp only [Nat.add_zero] at strict; simp only [pow_zero]; omega
    | succ j =>
      obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
      obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
      have ih := balanced_min (a:=p) (b:=q) (i:=i) (j:=j)
        (by unfold Balanced at *; omega) (by omega)
      simp only [pow_succ]
      unfold Balanced at *
      omega
termination_by i+j
decreasing_by omega

theorem cut_adm {a b : ℕ} (bal : Balanced a b) :
    Admissible (a+b) 0 (cutCost 0 a b) := by
  intro i j eq
  have := (balanced_min bal eq).1
  unfold cutCost
  omega

theorem cut_eq_iff {a b i j : ℕ} (bal : Balanced a b) (eq : i+j=a+b) :
    cutCost 0 i j = cutCost 0 a b ↔ Balanced i j := by
  have h := balanced_min bal eq
  unfold cutCost
  refine ⟨fun _ ↦ h.2 (by omega), fun h' ↦ ?_⟩
  have h'' := (balanced_min h' eq.symm).1
  omega

theorem halves (d : ℕ) : Balanced (d/2) ((d+1)/2) ∧ d/2+(d+1)/2=d := by
  unfold Balanced
  omega

def mid (d : ℕ) := cutCost 0 (d/2) ((d+1)/2)

theorem mid_adm (d : ℕ) : Admissible d 0 (mid d) :=
  Eq.mp (congrArg (fun t ↦ Admissible t 0 (mid d)) (halves d).2) (cut_adm (halves d).1)

theorem mid_iff (i j : ℕ) : cutCost 0 i j = mid (i+j) ↔ Balanced i j :=
  cut_eq_iff (halves (i+j)).1 (halves (i+j)).2.symm

end Block20
