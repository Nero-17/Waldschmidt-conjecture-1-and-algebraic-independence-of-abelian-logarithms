import Q484.MixedSlots.ThreeGridDSlotN7
namespace Q484.Crystal.NeroFirstCopy
open scoped Matrix Classical
noncomputable section
variable {I J : Type} {d : ℕ} (e : Coord I J ≃ Fin d)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

def threeGridDReadN7 (δ : ℂ) (D : Matrix (Fin d) (Fin d) ℂ)
    (l : Label I J) (a : Fin 2) : (Fin d → ℂ) →ₗ[ℂ] ℂ where
  toFun x := δ * (D⁻¹).mulVec x (threeGridDSlotN7 e l a)
  map_add' x y := by simp [Matrix.mulVec_add, mul_add]
  map_smul' c x := by
    simp [Matrix.mulVec_smul, mul_left_comm]

theorem threeGridDInverseN7 (δ : ℂ) (Ω₀ : Label I J → M₂)
    (hΩ : ∀ i, IsUnit (Ω₀ i).det)
    (htan : (receiveMatrix e δ (fun i => δ • (Ω₀ i)⁻¹)).det ≠ 0)
    (i : Label I J) (x : Fin d → ℂ) :
    let D := receiveMatrix e δ (fun l => δ • (Ω₀ l)⁻¹)
    (fun b => δ * (D⁻¹).mulVec x (threeGridDSlotN7 e i b)) =
      (Ω₀ i).mulVec (fun b => x (threeGridDSlotN7 e i b)) := by
  intro D
  have back : D.mulVec ((D⁻¹).mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr htan),
      Matrix.one_mulVec]
  have row : (fun b => x (threeGridDSlotN7 e i b)) =
      (δ • (Ω₀ i)⁻¹).mulVec (fun b => (D⁻¹).mulVec x (threeGridDSlotN7 e i b)) := by
    funext b
    exact (congrFun back (threeGridDSlotN7 e i b)).symm.trans
      (threeGridDMulVecN7 e δ Ω₀ ((D⁻¹).mulVec x) i b)
  rw [row, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (hΩ i), Matrix.one_mulVec]
  rfl

theorem threeGridDInverseReadN7 (δ : ℂ) (Ω₀ : Label I J → M₂)
    (hΩ : ∀ i, IsUnit (Ω₀ i).det)
    (htan : (receiveMatrix e δ (fun i => δ • (Ω₀ i)⁻¹)).det ≠ 0) :
    let D := receiveMatrix e δ (fun l => δ • (Ω₀ l)⁻¹)
    ∀ i x, ![threeGridDReadN7 e δ D i 0 x, threeGridDReadN7 e δ D i 1 x] =
      (Ω₀ i).mulVec (fun b => x (threeGridDSlotN7 e i b)) := by
  intro D i x
  refine Eq.trans ?_ (threeGridDInverseN7 e δ Ω₀ hΩ htan i x)
  funext b
  fin_cases b <;> rfl

theorem threeGridDInverseScalarN7 (δ : ℂ) (Ω₀ : Label I J → M₂)
    (htan : (receiveMatrix e δ (fun i => δ • (Ω₀ i)⁻¹)).det ≠ 0) (x : Fin d → ℂ) :
    let D := receiveMatrix e δ (fun l => δ • (Ω₀ l)⁻¹)
    δ * (D⁻¹).mulVec x (e (.inl ())) = x (e (.inl ())) := by
  intro D
  have back : D.mulVec ((D⁻¹).mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr htan),
      Matrix.one_mulVec]
  exact (threeGridDMulVecScalarN7 e δ Ω₀ ((D⁻¹).mulVec x)).symm.trans
    (congrFun back (e (.inl ())))

theorem threeGridDInverseTransposeN7 (δ : ℂ) (Ω₀ : Label I J → M₂)
    (hΩ : ∀ i, IsUnit (Ω₀ i).det)
    (htan : (receiveMatrix e δ (fun i => δ • (Ω₀ i)⁻¹)).det ≠ 0)
    (i : Label I J) (K : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) :
    let D := receiveMatrix e δ (fun l => δ • (Ω₀ l)⁻¹)
    (fun b => δ * (D⁻¹ * K)ᵀ j (threeGridDSlotN7 e i b)) =
      (Ω₀ i).mulVec (fun b => Kᵀ j (threeGridDSlotN7 e i b)) :=
  threeGridDInverseN7 e δ Ω₀ hΩ htan i (fun a => K a j)

#print axioms threeGridDInverseN7
#print axioms threeGridDInverseReadN7
#print axioms threeGridDInverseScalarN7
#print axioms threeGridDInverseTransposeN7
end
end Q484.Crystal.NeroFirstCopy

