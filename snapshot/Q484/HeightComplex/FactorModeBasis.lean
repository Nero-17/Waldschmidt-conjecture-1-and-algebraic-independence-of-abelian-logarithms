import Q484.HeightComplex.FactorModeMatrix
import Q484.HeightComplex.FactorModeColumns

namespace Q484.Height.ComplexFactor
open scoped Matrix
open Q484.FourierCut
noncomputable section
set_option maxHeartbeats 1000000
variable {d : ℕ} {I : Type} {K : I → Type}
  (e : AnalyticIndex K ≃ Fin d) (χ q : ∀ i, K i → ℂ)
  (P : Matrix (Fin d) (Fin d) ℂ) (s : Fin d → Bool)

def flipMap : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) where
  toFun := flipLabel s
  map_add' x y := by
    funext j
    by_cases h : s j = true <;> simp [flipLabel,h,add_comm]
  map_smul' a x := by
    funext j
    by_cases h : s j = true <;> simp [flipLabel,h]

def analyticFormsMap := P.mulVecLin.comp (flipMap s)

def shearRow : AnalyticIndex K → ((Fin d → ℂ) →ₗ[ℂ] ℂ)
  | none => LinearMap.proj (e none)
  | some (.inl (i,r)) => LinearMap.proj (logIndex e i r)
  | some (.inr ⟨i,j⟩) => LinearMap.proj (centerIndex e i j) +
      χ i j • LinearMap.proj (logIndex e i 0) - q i j • LinearMap.proj (logIndex e i 1)

def algebraicMatrix : Matrix (Fin d) (Fin d) ℂ :=
  LinearMap.toMatrix' ((LinearMap.pi (fun j => shearRow e χ q (e.symm j))).comp
    (analyticFormsMap P s))

theorem algebraic_apply (x : Fin d → ℂ) (j : AnalyticIndex K) :
    (algebraicMatrix e χ q P s *ᵥ x) (e j) =
      shearRow e χ q j (P *ᵥ flipLabel s x) := by
  rw [algebraicMatrix, LinearMap.toMatrix'_mulVec]
  change shearRow e χ q (e.symm (e j)) (P *ᵥ flipLabel s x) = _
  rw [e.symm_apply_apply]

theorem algebraic_unit (hP : IsUnit P.det) :
    IsUnit (algebraicMatrix e χ q P s).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  have he (j : AnalyticIndex K) := congrFun h (e j)
  simp only [algebraic_apply] at he
  have hv (i : I) (t : Fin 2) :
      (P *ᵥ flipLabel s x) (logIndex e i t) = (P *ᵥ flipLabel s y) (logIndex e i t) :=
    he (some (.inl (i,t)))
  have ha : P *ᵥ flipLabel s x = P *ᵥ flipLabel s y := by
    funext k
    obtain ⟨a,rfl⟩ := e.surjective k
    rcases a with _ | (⟨i,t⟩|⟨i,j⟩)
    · exact he none
    · exact hv i t
    · have hc := he (some (.inr ⟨i,j⟩))
      change (P *ᵥ flipLabel s x) (centerIndex e i j) +
          χ i j * (P *ᵥ flipLabel s x) (logIndex e i 0) -
          q i j * (P *ᵥ flipLabel s x) (logIndex e i 1) =
        (P *ᵥ flipLabel s y) (centerIndex e i j) +
          χ i j * (P *ᵥ flipLabel s y) (logIndex e i 0) -
          q i j * (P *ᵥ flipLabel s y) (logIndex e i 1) at hc
      rw [hv, hv] at hc
      exact add_right_cancel (sub_left_inj.mp hc)
  have hf := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det P).mpr hP) ha
  funext j
  by_cases hj : s j = true <;> simpa [flipLabel,hj] using congrFun hf j

def jetSymbol (C : Matrix (Fin d) (Fin d) ℂ) := modeTau • C⁻¹ᵀ

theorem jetSymbol_inverse (C : Matrix (Fin d) (Fin d) ℂ) (hC : IsUnit C.det) :
    (modeTau⁻¹ • Cᵀ) * jetSymbol C = 1 := by
  rw [jetSymbol, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul C hC, Matrix.transpose_one, inv_smul_smul₀ tau_ne]

theorem jetSymbol_axis (C : Matrix (Fin d) (Fin d) ℂ) (hC : IsUnit C.det) (l : Fin d) :
    C *ᵥ symbolDirections (jetSymbol C) l = Pi.single l 1 := by
  have hd : symbolDirections (jetSymbol C) l = C⁻¹ *ᵥ Pi.single l 1 := by
    funext j
    simp [symbolDirections, jetSymbol, Matrix.mulVec, dotProduct, Pi.single_apply,
      ← show modeTau = (2 * Real.pi * Complex.I : ℂ) from rfl,
      mul_div_cancel_left₀ _ tau_ne]
  rw [hd,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv C hC, Matrix.one_mulVec]

end
end Q484.Height.ComplexFactor
