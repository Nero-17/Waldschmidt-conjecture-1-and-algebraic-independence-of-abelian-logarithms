import Q484.OneEquation.AllPrimesOneEquation

namespace Q484.OneEquation
open Q484.NodeVary Q484.General Q484.Upper Q484.Readout Q484.Main
open Q484.Criterion Q484.MovingCompare Q484.Scales Q484.Stopping
open Q484.CompareFull Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid
open Q484.Smooth Q484.Corners Q484.Compression Finset MvPolynomial
open scoped Classical

variable {d : ℕ} {ι θ F : Type} [Fintype ι] [DecidableEq ι]
  [Fintype θ] [DecidableEq θ] [Field F] [NumberField F] [Algebra F ℂ]
  (K : Matrix (Fin d) (Fin d) (MvPolynomial ι F))
  (e : Fin d → F) (D : Matrix (Fin d) (Fin d) ℂ)

theorem orbit_of_coordinate_bounds
    (T : Matrix (Fin d) (Fin d) (MvPolynomial θ ℚ)) (h : Fin d → ℂ)
    (a : θ → ℝ) (n : θ → ℕ)
    (lift : ∀ z, ∃ u : θ → ℂ, direction K e (algebraMap F ℂ) D z =
      (T.map (eval₂Hom (Rat.castHom ℂ) u)).mulVec h ∧
      ∀ i, ‖u i‖ ≤ a i * (1 + ‖z‖) ^ n i) :
    ∀ z, ∃ u : θ → ℂ, direction K e (algebraMap F ℂ) D z =
      (T.map (eval₂Hom (Rat.castHom ℂ) u)).mulVec h ∧
      ‖u‖ ≤ (∑ i, |a i|) * (1 + ‖z‖) ^ (univ.sup n) := by
  intro z
  obtain ⟨u, hu, bound⟩ := lift z
  refine ⟨u, hu, (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_⟩
  intro i
  apply (bound i).trans
  exact mul_le_mul ((le_abs_self _).trans
    (single_le_sum (f := fun j => |a j|) (fun j _ => abs_nonneg _) (mem_univ i)))
    (pow_le_pow_right₀ (by exact le_add_of_nonneg_right (norm_nonneg z))
      (le_sup (f := n) (mem_univ i))) (by positivity) (by positivity)

theorem nonzero_of_sample_readout
    (k : ℕ) (c : (Fin k → Fin d) → ℚ) (β : ℂ) (f : MvPolynomial ι F)
    (read : ∀ z, continuousRationalFunctional ℂ c
      (polynomialSample k K e (algebraMap F ℂ) D z) =
      β * eval₂Hom (algebraMap F ℂ) z f)
    (z : ι → ℂ) (hz : continuousRationalFunctional ℂ c
      (polynomialSample k K e (algebraMap F ℂ) D z) ≠ 0) :
    f ≠ 0 ∧ β ≠ 0 := by
  rw [read z] at hz
  constructor
  · intro hf
    simp [hf] at hz
  · intro hb
    simp [hb] at hz

end Q484.OneEquation
