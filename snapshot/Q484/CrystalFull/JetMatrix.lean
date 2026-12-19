import Q484.JointCrystal.JetTransport
import Q484.JointCrystal.JetCentral
import Q484.Crystal.ColumnCount

namespace Q484.CrystalFull
open Matrix Q484.Crystal Q484.JointCrystal Q484.Criterion
noncomputable section
variable {ι κ K : Type} [Field K] [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]

private def movingOnly (v : Fin 2 → K) : Col ι κ → K
  | .moving a _ => v a
  | _ => 0

private theorem singularJet (B : Matrix (Fin 2) (Fin 2) K) (h : B.det = 0) :
    (pureJet ι κ B).det = 0 := by
  by_contra hn
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det (pureJet ι κ B)).mpr (isUnit_iff_ne_zero.mpr hn))
  have inj : Function.Injective B.mulVec := by
    intro v w hvw
    have he (x : Fin 2 → K) :
        pureJet ι κ B *ᵥ movingOnly x = movingOnly (B *ᵥ x) := by
      rw [pureJet, jetMatrix, LinearMap.toMatrix'_mulVec]
      funext s
      cases s <;> simp [jetMap, movingOnly, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv : (movingOnly v : Col ι κ → K) = movingOnly w := by
      apply hinj
      rw [he, he, hvw]
    exact funext fun a => congrFun hv (.moving a 0)
  exact (Matrix.isUnit_iff_isUnit_det B |>.mp
    (Matrix.mulVec_injective_iff_isUnit.mp inj)).ne_zero h

private def jetWeight (t : K) : Col ι κ → K
  | .log _ a | .moving a _ => if a = 0 then t else 1
  | _ => 1

variable [Fintype ι] [Fintype κ]

private theorem diagonalJet (t : K) :
    (pureJet ι κ !![t,0;0,1]).det = t ^ (Fintype.card ι + 2) := by
  have e : pureJet ι κ !![t,0;0,1] = diagonal (jetWeight t) := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [pureJet, jetMatrix, LinearMap.toMatrix'_mulVec]
    have hd (x : Col ι κ → K) : diagonal (jetWeight t) *ᵥ x =
        fun j => jetWeight t j * x j := by
      funext j
      simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    rw [hd]
    funext s
    cases s with
    | log i a | moving a i =>
      fin_cases a <;> simp [jetMap, jetWeight, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    | _ => simp [jetMap, jetWeight]
  rw [e, Matrix.det_diagonal, ← Equiv.prod_comp (Q484.Crystal.colEquiv (ι := ι) (κ := κ)).symm]
  simp [Fintype.prod_sum_type, Fintype.prod_prod_type, Q484.Crystal.colEquiv, jetWeight,
    Fin.prod_univ_two, pow_add, sq]

theorem jetMatrix_det_pow (B : Matrix (Fin 2) (Fin 2) K) (m : MarkIndex ι κ → K)
    (c : Cross ι κ K) :
    (jetMatrix B m c).det = B.det ^ (Fintype.card ι + 2) := by
  have e : jetMatrix B m c = pureJet ι κ B * jetMatrix 1 m c := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec]
    simp only [pureJet, jetMatrix, LinearMap.toMatrix'_mulVec]
    funext s
    cases s <;> simp [jetMap]
  rw [e, Matrix.det_mul, jetMatrix_det _ _ _ Matrix.det_one, mul_one]
  by_cases h : B.det = 0
  · rw [singularJet B h, h, zero_pow (by omega)]
  let D : Matrix (Fin 2) (Fin 2) K := !![B.det,0;0,1]
  have hd : D.det = B.det := by simp [D, Matrix.det_fin_two]
  have hu : IsUnit D.det := isUnit_iff_ne_zero.mpr (hd ▸ h)
  have hs : (D⁻¹ * B).det = 1 := by
    apply mul_left_cancel₀ hu.ne_zero
    rw [← Matrix.det_mul, ← mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul, mul_one, hd]
  calc
    _ = (pureJet ι κ (D * (D⁻¹ * B))).det := by
      rw [← mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul]
    _ = _ := by
      rw [pureJet_mul, Matrix.det_mul, pureJet_det _ hs, mul_one]
      exact diagonalJet B.det

theorem jet_sample_det_pow (k : ℕ) (U B A : Matrix (Fin 2) (Fin 2) ℂ)
    (m n : MarkIndex ι κ → ℂ) (c d : Cross ι κ ℂ) (f g : ℂ) :
    tensorCLM k (periodMatrix U * jetMatrix B m c)
      (polyH k (tensorPower k) (jetMatrix B m c) (jetMatrix A n d)
        (jetDirection ι κ ℂ) f g) =
      B.det ^ ((Fintype.card ι + 2) * k) • (tensorPower k (rawFrame U B m) -
        (f / g) • tensorPower k (rawFrame U A n)) := by
  rw [jet_sample_transport, jetMatrix_det_pow, pow_mul]

end
end Q484.CrystalFull
