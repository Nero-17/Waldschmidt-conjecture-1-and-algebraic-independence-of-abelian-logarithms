import JAllWitness
import JAllGrid
namespace Q484.OneEquation
open Q484.General Q484.Readout MvPolynomial

/-- The same rational form and polynomial work on every grid. The scalar
normalizing the readout is chosen before the grid or its point. -/
theorem fixed_readout_at_every_prolongation
    {ι F : Type} [Field F] [Algebra F ℂ] [Fintype ι] [DecidableEq ι]
    {k d : ℕ} (K : Matrix (Fin d) (Fin d) (MvPolynomial ι F))
    (e : Fin d → F) (D : Matrix (Fin d) (Fin d) ℂ)
    (f : MvPolynomial ι F) (c : (Fin k → Fin d) → ℚ)
    (β : ℂ) (hβ : β ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ c
      (polynomialSample k K e (algebraMap F ℂ) D z) =
        β * eval₂Hom (algebraMap F ℂ) z f) :
    ∃ a : ℂ, a * β = 1 ∧
      ∀ (L : Type) [Field L] [Algebra F L] [Algebra ℚ L]
        (I : Type) (grid : I → ι → ℤ) (i : I) (φ : L →ₐ[ℚ] ℂ),
        (∀ x : F, φ (algebraMap F L x) = algebraMap F ℂ x) →
        let value := eval (fun t => (grid i t : L)) (MvPolynomial.map (algebraMap F L) f)
        let result := continuousRationalFunctional ℂ c
          (polynomialSample k K e (algebraMap F ℂ) D (fun t => (grid i t : ℂ)))
        a * result = φ value ∧ (result ≠ 0 ↔ value ≠ 0) := by
  obtain ⟨a, ha, hall⟩ := fixed_readout_on_all_grids K e D f c β hβ read
  refine ⟨a, ha, ?_⟩
  intro L inst alg algq I grid i φ hext value result
  obtain ⟨hread,hzero⟩ := hall I (fun j t => (grid j t : ℂ)) i
  have heval := allGrid_eval φ hext (grid i) f
  refine ⟨hread.trans heval.symm, ?_⟩
  apply not_congr
  refine hzero.trans ?_
  change _ ↔ eval (fun t => (grid i t : L)) (MvPolynomial.map (algebraMap F L) f) = 0
  rw [← heval]
  exact ⟨fun h => φ.injective (h.trans (map_zero φ).symm), fun h => by rw [h, map_zero]⟩
end Q484.OneEquation
