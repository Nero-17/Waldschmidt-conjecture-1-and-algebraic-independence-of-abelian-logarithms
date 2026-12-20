import Q484.JointCrystal.CurveBoxFlow
namespace Q484.CrystalFull
open Matrix Q484.Crystal Q484.JointCrystal Q484.Height
noncomputable section
local notation "τ" => (2 * (Real.pi : ℂ) * Complex.I)
variable {ι κ : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
    (Ω B : Matrix (Fin 2) (Fin 2) ℂ) (m : MarkIndex ι κ → ℂ) (c : Cross ι κ ℂ)

def jetComplexPeriods : (Col ι κ → ℂ) →ₗ[ℂ] (Col ι κ → ℂ) where
  toFun x := fun
    | .scalar => x .scalar
    | .log i a => (Ω *ᵥ (fun b => x (.log i b))) a
    | .center j => τ * x (.center j)
    | .moving a b => (Ω *ᵥ (fun i => x (.moving i b))) a
    | .fixed a b => (Ω *ᵥ (fun i => x (.fixed i b))) a
  map_add' x y := by
    funext s
    cases s <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring
  map_smul' t x := by
    funext s
    cases s <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring

def jetComplexIncrement :=
  (jetMatrix B m c)⁻¹ * LinearMap.toMatrix' (jetComplexPeriods Ω)

theorem jetComplexIncrement_inverse (ho : Ω.det = τ) (hb : B.det ≠ 0) :
    τ • (jetComplexIncrement Ω B m c)⁻¹ =
      periodMatrix Ω.adjugate * jetMatrix B m c := by
  have ht : τ ≠ 0 := by exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hd : Ω.adjugate.det = τ := by simp [Matrix.det_adjugate,ho]
  have hp : LinearMap.toMatrix' (jetComplexPeriods (ι:=ι) (κ:=κ) Ω) *
      periodMatrix Ω.adjugate = τ • (1 : Matrix (Col ι κ) (Col ι κ) ℂ) := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,periodMatrix,
      LinearMap.toMatrix'_mulVec,smul_mulVec,one_mulVec]
    have h (v : Fin 2 → ℂ) : Ω *ᵥ (Ω.adjugate *ᵥ v) = τ • v := by
      rw [mulVec_mulVec,mul_adjugate,ho,smul_mulVec,one_mulVec]
    funext s
    cases s with
    | scalar => exact congrArg (fun a => a * (Pi.single i 1 : Col ι κ → ℂ) Col.scalar) hd
    | center j => rfl
    | log j a => exact congrFun (h (fun b => (Pi.single i 1 : Col ι κ → ℂ) (.log j b))) a
    | moving a b => exact congrFun (h (fun k => (Pi.single i 1 : Col ι κ → ℂ) (.moving k b))) a
    | fixed a b => exact congrFun (h (fun k => (Pi.single i 1 : Col ι κ → ℂ) (.fixed k b))) a
  have he : jetComplexIncrement Ω B m c * (periodMatrix Ω.adjugate * jetMatrix B m c) =
      τ • (1 : Matrix (Col ι κ) (Col ι κ) ℂ) := by
    rw [jetComplexIncrement,Matrix.mul_assoc,← Matrix.mul_assoc _ (periodMatrix Ω.adjugate),
      hp,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.nonsing_inv_mul _ (jetMatrix_unit B m c hb)]
  have hi : (jetComplexIncrement Ω B m c)⁻¹ =
      τ⁻¹ • (periodMatrix Ω.adjugate * jetMatrix B m c) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul,he,inv_smul_smul₀ ht]
  rw [hi,smul_inv_smul₀ ht]

theorem jetComplexPeriod_normalize (ho : Ω.det = τ) :
    Ω.adjugate = τ • Ω⁻¹ := by
  have ht : τ ≠ 0 := by exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rw [Matrix.inv_def, Ring.inverse_eq_inv,ho, smul_inv_smul₀ ht]

theorem jetComplexIncrement_basis {I : Type} [LinearOrder I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {d : ℕ} (h : Fin d ≃ Col I (PairIndex I))
    (a : MarkIndex I (PairIndex I) → ℂ) (b : Cross I (PairIndex I) ℂ)
    (ho : Ω.det = τ) (hb : B.det ≠ 0) :
    curveBoxBasis h (τ • Ω⁻¹) B a b =
      ((τ • (jetComplexIncrement Ω B a b)⁻¹).submatrix h h)ᵀ := by
  rw [← jetComplexPeriod_normalize Ω ho,jetComplexIncrement_inverse Ω B a b ho hb]
  rfl

end
end Q484.CrystalFull
