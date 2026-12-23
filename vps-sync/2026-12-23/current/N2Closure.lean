import JActualMilneClosureDimension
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

attribute [local instance] AbelianVariety.ambientTopology
open Module
theorem n2Closure (r : Q484.Refs25.Sources) (distance : corpetModel)
    (cutoff : ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
      {A : AbelianVariety K} (E : VectorExtension A) {m : ℕ}
      (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
      (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)),
      Q484.ChartFull.characterCutoff84 E u i q)
    (ball : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25)
    (A : AbelianVariety ℚ) (simple : d11ClosedSimple A)
    (mw : AddGroup.FG A.points)
    (powers : ∀ (P : AbelianVariety ℚ)
      (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety)),
      (∀ i, IsMonHom (π i)) →
      IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π) →
      MilneDegreeSections25 P) (p : ℕ) [Fact p.Prime] :
    ∃ (n : ℕ) (D : A.parameters (Fin n)) (log : A.pointsOver ℚ_[p] →+ (Fin n → ℚ_[p]))
      (V : AddSubgroup (A.pointsOver ℚ_[p])),
      A.goodParameters D ∧ A.normalizedLog p D (log.comp (A.extend ℚ_[p])) ∧
      Continuous log ∧ IsOpen (V : Set (A.pointsOver ℚ_[p])) ∧
      ∀ Γ : AddSubgroup A.points,
      let Z := closure (Γ.map (A.extend ℚ_[p]) : Set (A.pointsOver ℚ_[p])) ∩
        (V : Set (A.pointsOver ℚ_[p]))
      let S := Submodule.span ℚ_[p] (Set.range (fun x : Γ => log (A.extend ℚ_[p] x.val)))
      AddGroup.FG Γ ∧ (finrank ℤ Γ = 0 → finrank ℚ_[p] S = 0) ∧
      finrank ℚ_[p] S = min (finrank ℚ (lieSpace A.variety A.origin)) (finrank ℤ Γ) ∧
      ∃ O : Set S, IsOpen O ∧ ∃ e : Z ≃ₜ O, ∀ x : Z, (e x).val.val = log x := by
  letI : Module.Finite ℤ A.points := Module.Finite.iff_addGroup_fg.mpr mw
  obtain ⟨n,D,log,V,hD,hn,hc,ho,hΓ⟩ :=
    actualMilneClosureDimension r distance cutoff ball extension comparison boundary plane A simple mw powers p
  refine ⟨n,D,log,V,hD,hn,hc,ho,?_⟩
  intro Γ Z S
  have hfg : Module.Finite ℤ Γ := inferInstanceAs (Module.Finite ℤ Γ.toIntSubmodule)
  obtain ⟨hd,he⟩ := hΓ Γ
  refine ⟨Module.Finite.iff_addGroup_fg.mp hfg,?_,hd,he⟩
  intro hz
  exact hd.trans (by simp [hz])
end Q484.Main
