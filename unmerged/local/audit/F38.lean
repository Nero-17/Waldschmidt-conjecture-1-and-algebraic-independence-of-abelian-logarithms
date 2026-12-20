import Q484.Rank.ProjectedActual
import Q484.Rank.ClosurePositionActual
import Q484.Main.CharacterIntroduction25
import Q484.Refs25.IsogenyDegree

namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open Q484.Projection Q484.Projection.ProjectiveChart Q484.Division Q484.Local
open CategoryTheory AlgebraicGeometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
open Q484.Readout Q484.TangentBase MvPolynomial Q484.Refs25 CategoryTheory.Limits
open Q484.AddChange Q484.PositiveSection Q484.Mixed Q484.Arch
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
open Module
attribute [local instance] AbelianVariety.ambientTopology

theorem intrinsicClosureMilneMW26 (r : Q484.Refs25.Sources) (distance : corpetModel)
    (cutoff : ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
      {A : AbelianVariety K} (E : VectorExtension A) {m : ℕ}
      (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
      (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)),
      Q484.ChartFull.characterCutoff84 E u i q)
    (ball : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25)
    (mw : ∀ A : AbelianVariety ℚ, Module.Finite ℤ A.points) :
    ∀ (A : AbelianVariety ℚ), d11ClosedSimple A →
      (∀ (P : AbelianVariety ℚ)
        (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety)),
        (∀ i, IsMonHom (π i)) →
        IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π) →
        MilneDegreeSections25 P) →
      ∀ p : ℕ, ∀ [Fact p.Prime],
        ∃ (n : ℕ) (D : A.parameters (Fin n)), A.goodParameters D ∧
    ∃ log : A.pointsOver ℚ_[p] →+ (Fin n → ℚ_[p]),
      Continuous log ∧ A.normalizedLog p D (log.comp (A.extend ℚ_[p])) ∧
      ∀ (Γ : AddSubgroup A.points) (V : AddSubgroup (A.pointsOver ℚ_[p])),
      IsOpen (V : Set (A.pointsOver ℚ_[p])) → ∀ U : Submodule ℚ (lieSpace A.variety A.origin),
      finrank ℚ_[p] ((Submodule.span ℚ_[p] (log ''
        (closure (Γ.map (A.extend ℚ_[p]) : Set (A.pointsOver ℚ_[p])) ∩
          (V : Set (A.pointsOver ℚ_[p]))))).map (rationalSubspace ℚ_[p] (U.map (parameterDifferential A D))).mkQ) =
          min (finrank ℤ Γ) (finrank ℚ (lieSpace A.variety A.origin) - finrank ℚ U) := by
  intro A simple powers p hp
  letI : Module.Finite ℤ A.points := mw A
  obtain ⟨n,D,hD,_,_,log,_,hc,_,_,_,hn,_,hq,_⟩ :=
    (characterIntroduction25 r distance cutoff ball extension comparison boundary plane).2.2.2
      A simple (fun P π hom prod => d11MilneSectionsOfDegree25 P (powers P π hom prod)) p
  refine ⟨n,D,hD,log,hc,hn,?_⟩
  intro Γ V hV U
  letI := ambientAbelian ℚ_[p] A
  letI : CompactSpace (A.pointsOver ℚ_[p]) := proper_fieldPoints_compact A.variety ℚ_[p]
  have him : Set.range (fun x : Γ => log (A.extend ℚ_[p] x.val)) =
      log '' (Γ.map (A.extend ℚ_[p]) : Set (A.pointsOver ℚ_[p])) := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_, ⟨x.val,x.property,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  rw [log_span_closure_inter_open ℚ_[p] log hc _ V hV, ← him]
  have hb : Function.Bijective (parameterDifferential A D) := hD.2
  have hd := (LinearEquiv.ofBijective (parameterDifferential A D) hb).finrank_eq
  rw [finrank_pi, Fintype.card_fin] at hd
  have hi : Function.Injective ((parameterDifferential A D).comp U.subtype) :=
    hb.1.comp Subtype.val_injective
  have hu := LinearMap.finrank_range_of_inj hi
  rw [LinearMap.range_comp, Submodule.range_subtype] at hu
  rw [hq Γ (U.map (parameterDifferential A D)), hu, hd]

end Q484.Main
