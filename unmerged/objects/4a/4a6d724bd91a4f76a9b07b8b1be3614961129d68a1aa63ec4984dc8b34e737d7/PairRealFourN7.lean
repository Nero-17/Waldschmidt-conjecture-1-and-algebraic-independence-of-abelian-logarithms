import Q484.Crystal.PairRealMarkThreeN7
import Q484.Crystal.ExceptionNeroFirstManyLieQuotients
namespace Q484.Crystal
open Q484.CrystalFull NeroFirstCopy Q484.JointCrystal Q484.MixedSlots Q484.Height
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 2000000
theorem pairRealFourN7 {F K D : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [Field K] [CharZero K] [Algebra F K] [Ring D] [Algebra ℚ D]
    (ρ : D →ₐ[ℚ] Frame K) (ζ j : D) (U : Frame K) (P₀ : Frame ℂ)
    (Λ q : ℤ × ℤ →+ ℂ)
    (Λ' q' : Fin 4 → ℤ × ℤ →+ ℂ)
    (inj : ∀ l, Function.Injective (Λ' l))
    (hΩ : (!![Λ (1,0),Λ (0,1);q (1,0),q (0,1)] : M₂).det = 2 * Real.pi * Complex.I)
    (hΩ' : ∀ l, (!![Λ' l (1,0),Λ' l (0,1);q' l (1,0),q' l (0,1)] : M₂).det = 2 * Real.pi * Complex.I)
    (A : Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (R : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ)

    (scale : ∀ l, (R l).map (Int.castRingHom ℚ) = (firstQuotientScale l : ℚ) • B l)
    (idx : ∀ l, (R l).det = (firstQuotientScale l : ℤ)^2)
    (lift : ∀ (l : Fin 4), ∀ x y : ℤ, algebraMap F ℂ ((firstQuotientScale l : F)*A l 0 0) * Λ (x,y) =
      Λ' l (R l 0 0*x + R l 0 1*y,R l 1 0*x + R l 1 1*y))
    (b : ∀ l, A l 0 1 = 0)
    (G : Type) (H : Fin 4 → Type)
    [AddCommGroup G] [∀ l, AddCommGroup (H l)]
    (ex : ℂ × ℂ →+ G) (ey : ∀ l, ℂ × ℂ →+ H l)
    (df : Fin 4 → (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))
    (per : ∀ (l : Fin 4) z, ex z = 0 → ey l (df l z) = 0)
    (col₀ : ∀ l, df l (1,0) = (algebraMap F ℂ ((firstQuotientScale l : F)*A l 0 0),
        algebraMap F ℂ ((firstQuotientScale l : F)*A l 1 0)))
    (col₁ : ∀ l, df l (0,1) = (0,algebraMap F ℂ ((firstQuotientScale l : F)*A l 1 1)))
    (source : ∀ v, ex (Λ v,q v) = 0)
    (target : ∀ l z r, ey l (z,r) = 0 ↔ ∃ v, Λ' l v = z ∧ q' l v = r)
    (V : Fin 4 → Frame K)
    (natural : ∀ l, V l * ((firstQuotientScale l : F) • A l).map (algebraMap F K) =
      ρ (firstQuotientArrow (2*ζ+1) j l) * U)
    (fixed : firstFixedWindows (m := 1) (fun l => V l.2) (2 * Real.pi * Complex.I)
      (fun l => !![Λ' l.2 (1,0),Λ' l.2 (0,1);q' l.2 (1,0),q' l.2 (0,1)])
      P₀ (fun l => A l.2) (fun l => B l.2) (algebraMap F K)) :
    ∃ (P : Frame ℂ) (A : Fin 4 → Frame F) (B : Fin 4 → Frame ℚ),
      P.det = 2 * Real.pi * Complex.I ∧ (∀ l, (A l).det = 1) ∧ (∀ l, (B l).det = 1) ∧
      firstFixedWindows (m := 1)
        (fun l => ρ (firstQuotientArrow (2*ζ+1) j l.2) * U *
          (((firstQuotientScale l.2 : F) • A l.2).map (algebraMap F K))⁻¹)
        (2 * Real.pi * Complex.I)
        (fun l => (A l.2).map (algebraMap F ℂ) * P * ((B l.2).map (algebraMap ℚ ℂ))⁻¹)
        P₀ (fun l => A l.2) (fun l => B l.2) (algebraMap F K) := by
  let P : M₂ := !![Λ (1,0),Λ (0,1);q (1,0),q (0,1)]
  let T := fun l => (!![Λ' l (1,0),Λ' l (0,1);q' l (1,0),q' l (0,1)] : M₂)
  have pos (l : Fin 4) : 0 < firstQuotientScale l := by fin_cases l <;> decide
  have perEq (l : Fin 4) : (A l).map (algebraMap F ℂ) * P = T l * (B l).map (algebraMap ℚ ℂ) :=
    firstBostLie (algebraMap F ℂ) ex (ey l) (df l) (LinearEquiv.refl ℂ _) (LinearEquiv.refl ℂ _)
      (per l) (A l) (B l) (R l) (firstQuotientScale l) (pos l) (scale l) (col₀ l) (col₁ l)
      (b l) Λ q (Λ' l) (q' l) (inj l) (lift l) source (target l)
  have hB := fun l => firstIndex (R l) (B l) (firstQuotientScale l) (pos l) (scale l) (idx l)
  have hd : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hA := fun l => firstIntegral (algebraMap F ℂ) (A l) (B l) P (T l) _ hd
    hΩ (hΩ' l) (hB l) (perEq l)
  refine ⟨P,A,B,hΩ,hA,hB,?_⟩
  have hv (l : Fin 4) : ρ (firstQuotientArrow (2*ζ+1) j l) * U *
      (((firstQuotientScale l : F) • A l).map (algebraMap F K))⁻¹ = V l := by
    have unit : IsUnit (((firstQuotientScale l : F) • A l).map (algebraMap F K)).det := by
      rw [show (((firstQuotientScale l : F) • A l).map (algebraMap F K)).det = algebraMap F K ((firstQuotientScale l : F) • A l).det from ((algebraMap F K).map_det _).symm,Matrix.det_smul,hA,mul_one]
      exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr (pos l).ne'))).map (algebraMap F K)
    rw [← natural l,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ unit,Matrix.mul_one]
  have ht (l : Fin 4) : (A l).map (algebraMap F ℂ) * P * ((B l).map (algebraMap ℚ ℂ))⁻¹ = T l := by
    have unit : IsUnit ((B l).map (algebraMap ℚ ℂ)).det := by
      rw [show ((B l).map (algebraMap ℚ ℂ)).det = algebraMap ℚ ℂ (B l).det from ((algebraMap ℚ ℂ).map_det _).symm,hB,map_one]
      exact isUnit_one
    rw [perEq,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ unit,Matrix.mul_one]
  simp only [hv,ht]
  exact fixed
#print axioms pairRealFourN7
end Q484.Crystal

