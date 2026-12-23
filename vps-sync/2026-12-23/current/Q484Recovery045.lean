import JActualHeightIntegralProjection
import JActualHeightRegulator
import Mathlib.LinearAlgebra.Matrix.Nonsingular

namespace Q484.Height
theorem recovery045 {p : ℕ} [Fact p.Prime]
    {I : Type} [Fintype I] [DecidableEq I]
    {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    (N : Submodule ℤ_[p] (I → ℤ_[p])) (a : ℕ)
    (cover : ∀ z : I → ℤ_[p], (p : ℤ_[p]) ^ a • z ∈ N)
    (projection : M ≃ₗ[ℤ_[p]] N) (b : Module.Basis I ℤ_[p] M)
    {L : Type} [Field L] [Algebra ℚ_[p] L] (G : Matrix I I ℚ_[p]) :
    ∃ B : Matrix I I ℤ, ∃ c : Module.Basis I ℤ_[p] M,
      (∀ i, ∀ x : M, (projection x : I → ℤ_[p]) = (fun j => (B j i : ℤ_[p])) ↔ x = c i) ∧
      B.det ≠ 0 ∧
      let D := B.map (Int.castRingHom ℚ_[p])
      let H := D.transpose * G * D
      D.det ≠ 0 ∧ H.det = (B.det : ℚ_[p]) ^ 2 * G.det ∧
      ∃ (q : ℚ) (u : ℤ_[p]ˣ),
        (H.map (algebraMap ℚ_[p] L)).det =
          algebraMap ℚ_[p] L (((u : ℤ_[p]) : ℚ_[p]) * ((B.det : ℚ_[p]) ^ 2 * q)) := by
  obtain ⟨B,c,hc⟩ := actualLiftedIntegerBasis N a cover projection b
  have hi : LinearIndependent ℤ_[p] (B.map (Int.castRingHom ℤ_[p])).col := by
    have he : (B.map (Int.castRingHom ℤ_[p])).col =
        N.subtype ∘ (c.map projection) := by
      funext i
      exact ((hc i (c i)).mpr rfl).symm
    rw [he]
    exact (c.map projection).linearIndependent.map' N.subtype (Submodule.ker_subtype _)
  have hn := Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.Nonsingular.of_linearIndependent_col hi)
  have hb : B.det ≠ 0 := by
    intro he
    apply hn
    exact ((Int.castRingHom ℤ_[p]).map_det B).symm.trans (by rw [he,map_zero])
  refine ⟨B,c,hc,hb,?_⟩
  intro D H
  refine ⟨?_,actualIntegerRegulatorImage (L := L) B G⟩
  have hdet : D.det = (B.det : ℚ_[p]) := ((Int.castRingHom ℚ_[p]).map_det B).symm
  rw [hdet]
  exact_mod_cast hb
end Q484.Height
