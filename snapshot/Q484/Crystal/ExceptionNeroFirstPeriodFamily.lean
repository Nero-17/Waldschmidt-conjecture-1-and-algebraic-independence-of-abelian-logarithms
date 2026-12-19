import Q484.Crystal.ExceptionNeroFirstPeriodPair
import Q484.Crystal.ExceptionNeroFirstIsogeny
namespace Q484.Crystal.NeroFirstCopy
local notation "M₂" => Matrix (Fin 2) (Fin 2)
theorem firstPeriodFamily {I F : Type} [Field F] [CharZero F]
    (σ : F →+* ℂ) (G : I → Type) (H : I × Fin 4 → Type)
    [∀ i, AddCommGroup (G i)] [∀ l, AddCommGroup (H l)]
    (e : ∀ i, ℂ × ℂ →+ G i) (e' : ∀ l, ℂ × ℂ →+ H l)
    (f : ∀ l : I × Fin 4, G l.1 →+ H l)
    (A : I × Fin 4 → M₂ F) (B : I × Fin 4 → M₂ ℚ)
    (R : I × Fin 4 → M₂ ℤ)
    (Λ η : I → ℤ × ℤ →+ ℂ) (Λ' η' : I × Fin 4 → ℤ × ℤ →+ ℂ)
    (inj : ∀ l, Function.Injective (Λ' l))
    (α : I × Fin 4 → ℂ)
    (a : ∀ l, σ (A l 0 0) = α l) (b : ∀ l, A l 0 1 = 0)
    (hΛ : ∀ l x y, α l * Λ l.1 (x,y) =
      Λ' l (R l 0 0*x + R l 0 1*y,R l 1 0*x + R l 1 1*y))
    (source : ∀ i v, e i (Λ i v,η i v) = 0)
    (target : ∀ l z w, e' l (z,w) = 0 ↔ ∃ v, Λ' l v = z ∧ η' l v = w)
    (natural : ∀ l z w, e' l (σ (A l 0 0)*z + σ (A l 0 1)*w,
        σ (A l 1 0)*z + σ (A l 1 1)*w) = f l (e l.1 (z,w)))
    (scale : ∀ l, (R l).map (Int.castRingHom ℚ) = (firstDenominator l.2 : ℚ) • B l) :
    ∀ l : I × Fin 4, ((firstDenominator l.2 : F)⁻¹ • A l).map σ *
      !![Λ l.1 (1,0),Λ l.1 (0,1);η l.1 (1,0),η l.1 (0,1)] =
      !![Λ' l (1,0),Λ' l (0,1);η' l (1,0),η' l (0,1)] * (B l).map (Rat.castHom ℂ) := by
  intro l
  have h := firstPeriodPair (e l.1) (e' l) (f l) ((A l).map σ) (R l)
    (Λ l.1) (Λ' l) (η l.1) (η' l) (inj l) (α l) (a l)
    (by simp [Matrix.map_apply,b l]) (hΛ l) (source l.1) (target l) (natural l)
  have ha : ((firstDenominator l.2 : F)⁻¹ • A l).map σ =
      (firstDenominator l.2 : ℂ)⁻¹ • (A l).map σ := by
    ext i j
    simp [Matrix.map_apply]
  have hr : (R l).map (Int.castRingHom ℂ) =
      (firstDenominator l.2 : ℂ) • (B l).map (Rat.castHom ℂ) := by
    ext i j
    have h' := congrArg (fun M : M₂ ℚ => (Rat.castHom ℂ) (M i j)) (scale l)
    simpa [Matrix.map_apply] using h'
  have hn : (firstDenominator l.2 : ℂ) ≠ 0 := by exact_mod_cast firstDenominator_ne l.2
  rw [ha, Matrix.smul_mul, h, hr, Matrix.mul_smul, inv_smul_smul₀ hn]
#print axioms firstPeriodFamily
end Q484.Crystal.NeroFirstCopy
