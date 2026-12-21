import Q484.Curve.SectionTwelveFiveTest
import Q484.Curve.MordellWeilRanks

import Q484.Curve.SigmaFullSpace
import Q484.Curve.SigmaModelDichotomy
import Q484.Curve.SigmaSimpleField
import Q484.Curve.SigmaRankSaturation
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj Matrix ComplexConjugate
attribute [local instance] fieldPointModule endTensorModule endTensorTower endRatAlgebra
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 250000

theorem sectionTwelveFive {k F L : Type} [Field k] [CharZero k] [Field F] [CharZero F] [IsAlgClosed F] [Algebra F ℂ]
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
    let Γ := (modelInclusion A B iso).range
    let w := fun j => modelInclusion A B iso (v j)
    let U := Submodule.span ℚ (rationalTensor A.points '' logPreimage Γ log L)
    ∀ (P : Basis (Fin m) D (ℚ ⊗[ℤ] B.points)), (∀ i, rationalTensor B.points (v i) = P i) →
    ∃ (a : σ → ℕ) (T : (Fin d → F) ≃ₗ[F] ((Σ s : σ, Fin n × Fin (a s)) → F))
      (ρ : (ℚ ⊗[ℤ] fieldEndRing A F) →ₐ[ℚ] Module.End F (Fin d → F)),
    (∀ (s : σ) (b : Fin (a s)) (f : B.variety ⟶ B.variety) [IsMonHom f],
      (Matrix.of fun z k => T (Pi.single k 1) ⟨s,z,b⟩) *
        A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull (fieldEndLift A B iso f)
            (MonObj.one_comp (X := fieldSource F) (fieldEndLift A B iso f))) =
      W ((1 : F) ⊗ₜ[ℚ] R (rationalTensor (fieldEndRing B F)
        (fieldEnd B F f))) s * (Matrix.of fun z k => T (Pi.single k 1) ⟨s,z,b⟩)) ∧
    (d = ∑ s, n * a s) ∧ (finrank ℚ D = Fintype.card σ * n ^ 2) ∧  
    finrank L (Submodule.span L (log '' (Γ : Set A.points))) = ∑ s, n * min (a s) (m*n) ∧
    (∀ x : Fin d → F, (fun i => algebraMap F L (x i)) ∈
      Submodule.span L (log '' (Γ : Set A.points)) ↔
      ∀ s, m*n < a s → simpleProjection a T s x = 0) ∧
    ((∑ s, n * min (a s) (m*n)) = d → logPreimage Γ log L = Set.univ) ∧
    (∀ f : A.variety ⟶ A.variety, ∀ [IsMonHom f],
      ρ (rationalTensor _ (fieldEnd A F f)) =
        Matrix.toLin' (A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
          (C.pull f (MonObj.one_comp (X := fieldSource F) f)))) ∧
    ((∑ s, n * min (a s) (m*n)) < d →
    let S := sigmaFieldSpace m n a ρ.toRingHom (simpleProjection a T)
    (∃ inc : (ℚ ⊗[ℤ] fieldEndRing B F) →ₐ[ℚ] (ℚ ⊗[ℤ] fieldEndRing A F),
      Function.Injective inc ∧
      (∀ (f : B.variety ⟶ B.variety) [IsMonHom f],
        inc (rationalTensor _ (fieldEnd B F f)) =
          rationalTensor _ (fieldEnd A F (fieldEndLift A B iso f))) ∧
      (inc.comp R.symm.toAlgHom).range ≤ S ∧
      (∀ u, u ∈ S ↔ ρ u ∈ Submodule.span F (Set.range fun t : D => ρ (inc (R.symm t)))) ∧
      ((S = (inc.comp R.symm.toAlgHom).range ∧ finrank ℚ U = finrank ℤ B.points ∧
          logPreimage Γ log L = divisionSet Γ) ∨
        (finrank ℚ S.toSubmodule = 2 * finrank ℚ D ∧ finrank ℚ U = 2 * finrank ℤ B.points ∧
          ∀ s, a s * finrank ℚ D = d*n))) ∧
    finrank ℚ U = m * finrank ℚ S.toSubmodule ∧
    U = ⨆ i, LinearMap.range (fieldSigmaRow A S w i) ∧
    ∀ y ∈ U, ∃! x : ∀ i, LinearMap.range (fieldSigmaRow A S w i), ∑ i, (x i).val = y) := by
  letI := fieldEndBasisModule B F R
  letI := fieldEndBasisTower B F R
  dsimp only
  intro P hv
  obtain ⟨a,T,hT,hdim,hD,dim,alg,_,unsat,ρ,deriv,test⟩ :=
    sectionTwelveFiveTest m n σ P W A C p good B iso ff polar main hd
      (LinearEquiv.refl ℚ _) R (fun s x => by
        change s • x = R.symm (R s) • x
        rw [R.symm_apply_apply]) log hl v hv
  obtain ⟨inc,inj,hinc⟩ := sigmaFieldInclusion A B iso (ff A)
  have him : log '' ((modelInclusion A B iso).range : Set A.points) =
      Set.range (fun x => log (modelInclusion A B iso x)) := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,⟨x,rfl⟩,rfl⟩
  rw [← him] at dim alg
  refine ⟨a,T,ρ,hT,hdim,hD,dim,alg,?_,deriv,?_⟩
  · intro full
    have ht := Submodule.eq_top_of_finrank_eq
      (dim.trans (full.trans (by rw [finrank_pi,Fintype.card_fin])))
    ext x
    change log x ∈ Submodule.span L (log '' ((modelInclusion A B iso).range : Set A.points)) ↔ _
    rw [ht]
    simp
  intro lt
  have proper : Submodule.span L (log '' ((modelInclusion A B iso).range : Set A.points)) ≠ ⊤ := by
    intro ht
    rw [ht,finrank_top,finrank_pi,Fintype.card_fin] at dim
    exact (Nat.ne_of_lt lt) dim.symm
  have small := unsat proper
  have below := sigmaContainsBase m A B iso C good R W a T ρ hT deriv inc hinc
  obtain ⟨hr,hs,hu⟩ := sigmaActualRank A B iso R v main C good p hd log hl polar
    (sigma_split_actual L p ff polar) ff simple
    (sigmaFieldSpace m n a ρ.toRingHom (simpleProjection a T)) P hv proper test
  refine ⟨⟨inc,inj,hinc,below,?_⟩,hr,hs,hu⟩
  have nat := sigmaPeriodIntegral A C good ρ deriv period natural
  have dich := sigmaModelDichotomy L p ff polar A B iso C good R W a T ρ hT deriv inc hinc
    hdim hD small period e he nat
  refine ⟨?_,?_⟩
  · have compat := sigmaBaseIntertwine A B iso C good R W a T ρ hT deriv inc hinc
    apply sigmaFullSpace a T ρ.toRingHom (inc.comp R.symm.toAlgHom) W compat
    rcases dich with eq|⟨_,balance⟩
    · exact Or.inr eq
    left
    obtain ⟨i,hi⟩ := small
    intro s
    have eq := Nat.eq_of_mul_eq_mul_right (show 0 < finrank ℚ D from Module.finrank_pos)
      ((balance s).trans (balance i).symm)
    rw [eq]
    exact hi
  have rank : finrank ℤ B.points = m * finrank ℚ D := by
    rw [← mordell_weil_rank,(P.equivFun.restrictScalars ℚ).finrank_eq,Module.finrank_pi_fintype]
    simp
  rcases dich with h|h
  · have baseDim : finrank ℚ (inc.comp R.symm.toAlgHom).range.toSubmodule = finrank ℚ D :=
      LinearMap.finrank_range_of_inj (f := (inc.comp R.symm.toAlgHom).toLinearMap)
        (inc.comp R.symm.toAlgHom).injective
    refine Or.inl ⟨h,by rw [hr,h,baseDim,rank],?_⟩
    refine modelRankSaturation A B iso R log P (finiteSigmaRows _ hs) ?_
    rw [hr,h,baseDim]
  · exact Or.inr ⟨h.1,by rw [hr,h.1,rank]; ring,h.2⟩

end Q484.Curve
