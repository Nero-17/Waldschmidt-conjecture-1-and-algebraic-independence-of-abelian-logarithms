import Q484.Curve.SectionTwelveFiveBlocks
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj Matrix ComplexConjugate
attribute [local instance] fieldPointModule endTensorModule endTensorTower endRatAlgebra
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 250000

private theorem third45Rows {V : Type} [AddCommGroup V] [Module ℚ V] {m : ℕ}
    (U : Submodule ℚ V) (rows : Fin m → Submodule ℚ V)
    (span : U = ⨆ i, rows i)
    (unique : ∀ y ∈ U, ∃! x : ∀ i, rows i, ∑ i, (x i).val = y) :
    let addRows := fun x : ∀ i, rows i => ∑ i, (x i).val
    Function.Injective addRows ∧ Set.range addRows = (U : Set V) := by
  classical
  let addRows := fun x : ∀ i, rows i => ∑ i, (x i).val
  have sum_mem (x : ∀ i, rows i) : addRows x ∈ U := by
    rw [span]
    unfold addRows
    apply Submodule.sum_mem
    intro i _
    exact (le_iSup (fun j => rows j) i) (x i).property
  change Function.Injective addRows ∧ Set.range addRows = (U : Set _)
  constructor
  · intro x z hxz
    exact (unique (addRows z) (sum_mem z)).unique hxz rfl
  · apply Set.ext
    intro y
    constructor
    · rintro ⟨x,rfl⟩
      exact sum_mem x
    · intro hy
      obtain ⟨x,hx,_⟩ := unique y hy
      exact ⟨x,hx⟩

theorem third45DirectSum {k F L : Type} [Field k] [CharZero k] [Field F] [CharZero F] [IsAlgClosed F] [Algebra F ℂ]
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
    (simple : modelSimple A B iso)
    {n : ℕ} {σ : Type*} [Fintype σ]
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F)) :
    letI := fieldEndBasisModule B F R
    ∀ (P : Basis (Fin m) D (ℚ ⊗[ℤ] B.points)), (∀ i, rationalTensor B.points (v i) = P i) →
    ∃ (a : σ → ℕ) (T : (Fin d → F) ≃ₗ[F] ((Σ s : σ, Fin n × Fin (a s)) → F))
      (ρ : (ℚ ⊗[ℤ] fieldEndRing A F) →ₐ[ℚ] Module.End F (Fin d → F)),
    d = ∑ s, n * a s ∧
    finrank L (Submodule.span L (log '' ((modelInclusion A B iso).range : Set A.points))) =
      ∑ s, n * min (a s) (m*n) ∧
    ((∑ s, n * min (a s) (m*n)) < d →
    let S := sigmaFieldSpace m n a ρ.toRingHom (simpleProjection a T)
    let Γ := (modelInclusion A B iso).range
    let w := fun j => modelInclusion A B iso (v j)
    let U := Submodule.span ℚ (rationalTensor A.points '' logPreimage Γ log L)
    finrank ℚ U = m * finrank ℚ S.toSubmodule ∧
    U = ⨆ i, LinearMap.range (fieldSigmaRow A S w i) ∧
    let addRows := fun x : ∀ i, LinearMap.range (fieldSigmaRow A S w i) => ∑ i, (x i).val
    Function.Injective addRows ∧ Set.range addRows = (U : Set (ℚ ⊗[ℤ] A.points))) := by
  letI := fieldEndBasisModule B F R
  intro P hv
  obtain ⟨a,T,ρ,_,hdim,_,dim,_,_,deriv,rest⟩ :=
    sectionTwelveFive A B iso R v main C good p hd log hl polar period e he natural ff simple W P hv
  refine ⟨a,T,ρ,hdim,dim,?_⟩
  intro hsmall
  obtain ⟨_,rank,span,unique⟩ := rest hsmall
  refine ⟨rank,span,?_⟩
  exact third45Rows _ (fun i => LinearMap.range (fieldSigmaRow A
    (sigmaFieldSpace m n a ρ.toRingHom (simpleProjection a T))
    (fun j => modelInclusion A B iso (v j)) i)) span unique

end Q484.Curve
