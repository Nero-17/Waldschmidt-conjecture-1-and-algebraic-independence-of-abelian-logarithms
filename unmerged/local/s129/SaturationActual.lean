import Q484.Curve.SigmaGeometricSaturation
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj Matrix ComplexConjugate
attribute [local instance] fieldPointModule endTensorModule endTensorTower endRatAlgebra
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 250000

theorem sigmaGeometricSaturationActual {k F L : Type} [Field k] [CharZero k] [Field F] [CharZero F] [IsAlgClosed F] [Algebra F ℂ]
    [Algebra.IsAlgebraic ℚ F] [Algebra k F] [Algebra.IsAlgebraic k F] [Countable F] [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra F L] [IsAlgClosed L] {m d : ℕ}
    (A : AbelianVariety F) (B : AbelianVariety k) (iso : A.variety ≅ ambientBase B.variety F)
    [IsMonHom iso.hom] [IsMonHom iso.inv]
    {D : Type} [DivisionRing D] [CharZero D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    (R : (ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D) (v : Fin m → B.points)
    (main : allPlacesAbelianLogarithm) (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (log : A.points →+ (Fin d → L)) (hl : A.normalizedLog p C log)
    (polar : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i], IsClosedImmersion i.left →
      ∃ (Y : AbelianVariety F) (φ : P.variety ⟶ Y.variety),
        IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    [Nontrivial (ℚ ⊗[ℤ] fieldEndRing A F)] [FiniteDimensional ℚ (ℚ ⊗[ℤ] fieldEndRing A F)]
    {M : Type} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    [Module (ℚ ⊗[ℤ] fieldEndRing A F) M] [IsScalarTower ℚ (ℚ ⊗[ℤ] fieldEndRing A F) M]
    (period : M →ₗ[ℚ] (Fin d → ℂ))
    (e : (ℂ ⊗[ℚ] M) ≃ₗ[ℂ] ((Fin d → ℂ) × (Fin d → ℂ)))
    (he : ∀ x : M, e ((1 : ℂ) ⊗ₜ[ℚ] x) = (period x, fun i => conj (period x i)))
    (natural : ∀ (f : A.variety ⟶ A.variety) [IsMonHom f] (x : M),
      period (rationalTensor _ (fieldEnd A F f) • x) =
        (A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull f (MonObj.one_comp (X := fieldSource F) f))).map (algebraMap F ℂ) *ᵥ period x)

    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (simple : sigmaGeoSimple A)
    {J : Type*} [Fintype J] (b : J → M)
    (Λ : AddSubgroup M) (gen : AddSubgroup.closure (Set.range b) = Λ)
    (hΛ : Submodule.span ℚ (Λ : Set M) = ⊤)
    (chow : ∀ f : Module.End ℂ (Fin d → ℂ),
      (∀ x ∈ Λ, ∃ y ∈ Λ, f (period x) = period y) →
      ∃ u : (ℚ ⊗[ℤ] fieldEndRing A F), ∀ x : M, f (period x) = period (u • x))
    (small : m * finrank ℚ D < d) :
    letI := fieldEndBasisModule B F R
    let Γ := (modelInclusion A B iso).range
    ∀ (P : Basis (Fin m) D (ℚ ⊗[ℤ] B.points)), (∀ i, rationalTensor B.points (v i) = P i) →
    ∀ x ∈ logPreimage Γ log L, ∃ (b : ℕ) (y : A.points), 0 < b ∧ y ∈ Γ ∧
      ∃ t : ℕ, 0 < t ∧ t • (b • x - y) = 0 := by
  letI := fieldEndBasisModule B F R
  dsimp only
  intro P hv x hx
  have h := sigmaGeometricSaturation A B iso R v main C good p hd log hl polar
    period e he natural ff simple b Λ gen hΛ chow small P hv
  rw [h] at hx
  obtain ⟨n, hn, hmem⟩ := hx
  exact ⟨n, n • x, hn, hmem, 1, Nat.one_pos, by simp⟩

end Q484.Curve
