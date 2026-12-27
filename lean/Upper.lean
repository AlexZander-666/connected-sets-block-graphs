import Envelope

/-! # Exact loss in the upper comparison -/
namespace Block20

theorem pow_one (i : ℕ) : 2^i = (1 : ℕ) ↔ i = 0 := by
  cases i with
  | zero => simp
  | succ i => rw [pow_succ]; omega

theorem upper_loss (i j k l : ℕ) :
    cap (i+j) (k+l+1) + peakH i k + peakH j l + 2*2^i + 2*2^j =
    cap i k + cap j l + peakH i k * peakH j l + 2*(2^i*2^j) + 1 := by
  unfold cap floorH
  rw [peak_mul, pow_add]
  ring

theorem upper_d (i j : ℕ) :
    2*2^i + 2*2^j ≤ 2*(2^i*2^j) + 2 ∧
    (2*2^i + 2*2^j = 2*(2^i*2^j) + 2 → i=0 ∨ j=0) := by
  have di := dpos i
  have dj := dpos j
  rw [← pow_one, ← pow_one]
  have large : 1 < 2^i → 1 < 2^j → 2*2^i + 2*2^j < 2*(2^i*2^j) + 2 :=
    fun _ _ ↦ by nlinarith
  exact ⟨by nlinarith,fun _ ↦ by omega⟩

theorem upper_product {p q h g : ℕ} (hs : 2 ≤ h) (gs : 2 ≤ g)
    (hp : h ≤ p) (gq : g ≤ q) :
    h*g + p + q ≤ p*q + h + g ∧
    (h*g + p + q = p*q + h + g → h=p ∧ g=q) := by
  have ha : h*g + p ≤ p*g + h := by nlinarith
  have hb : p*g + q ≤ p*q + g := by nlinarith
  have he : h < p → h*g + p < p*g + h := fun lt ↦ by nlinarith
  have ge : g < q → p*g + q < p*q + g := fun lt ↦ by nlinarith
  omega

theorem upper_combine {i j k l h g n₁ n₂ n : ℕ} (hs : 2 ≤ h) (gs : 2 ≤ g)
    (hp : h ≤ peakH i k) (gq : g ≤ peakH j l)
    (a : n₁+1 ≤ cap i k) (b : n₂+1 ≤ cap j l)
    (num : n+h+g=n₁+n₂+h*g) :
    n+1 ≤ cap (i+j) (k+l+1) ∧
    (n+1 = cap (i+j) (k+l+1) ↔
      n₁+1=cap i k ∧ n₂+1=cap j l ∧ h=peakH i k ∧ g=peakH j l ∧ (i=0 ∨ j=0)) := by
  have loss := upper_loss i j k l
  have base := upper_d i j
  have mix := upper_product hs gs hp gq
  refine ⟨by omega, ⟨fun _ ↦ by omega, ?_⟩⟩
  rintro ⟨e1,e2,hp',gq',e⟩
  rw [hp',gq'] at num
  rcases e with rfl | rfl <;> simp only [pow_zero,one_mul,mul_one] at loss <;> omega


end Block20
