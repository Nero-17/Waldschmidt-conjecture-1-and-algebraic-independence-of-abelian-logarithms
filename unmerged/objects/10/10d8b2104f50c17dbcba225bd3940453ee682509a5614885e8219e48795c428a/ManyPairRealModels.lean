import Q484.JointCrystal.ManyPairComplexChange
import Q484.JointCrystal.ManyPairAffineDescend
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry Q484.Readout WeierstrassCurve.Affine
open Q484.HeightFull Q484.AddChange Q484.Height.MarkedProjection Q484.Quant
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
open Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra weierstrassAction
theorem manyPairRealModels {S K D : Type} [Field K] [NumberField K] [Field D]
    [Algebra K D] [IsGalois K D] [DecidableEq D] [Algebra K ℂ] [Algebra D ℂ] [IsScalarTower K D ℂ]
    (M : Option S → ManyNodeVectorModel K) (g₂ g₃ : Option S → K)
    (R : ∀ i, MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ i))
    (betti : ∀ i, CurveBetti (markedShort (g₂ i) (g₃ i)) D)
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (hS : ∀ i, (E i).S = (R i.1).S)
    (hX : ∀ i, (E i).X = (R i.1).X)
    (hY : ∀ i, (E i).Y = (R i.1).Y)
    (uD : ∀ i, (M i).A.pointsOver ℂ ≃+ Point (((markedShort (g₂ i) (g₃ i)).baseChange D).baseChange ℂ))
    (b : ∀ i, (M i).A.pointsOver D ≃+ Point ((markedShort (g₂ i) (g₃ i)).baseChange D))
    (ha : ∀ i z, (R i).S z ≠ 0 → ∃ h, (betti i).exp z = .some ((R i).X z) ((R i).Y z / 2) h)
    (hz : ∀ i z, (R i).S z = 0 ↔ (betti i).exp z = 0)
    (hexp : ∀ i z, (betti i).exp z = uD i ((R i).projC z))
    (hcD : ∀ i a, uD i (restrictPoints (M i).A.variety (fieldTowerArrow K D ℂ) a) =
      complexPointEmbedding (markedShort (g₂ i) (g₃ i)) D (b i a))
    (hb : ∀ i (g : D ≃ₐ[K] D) z, b i (g • z) = g • b i z)
    (compat : ∀ i z x y h, b i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum D) ∈ (M i).e ⁻¹ᵁ U K 2, pivotRatios (M i).e 2 z hy = ![x,y,1]) :
    ∀ (F : IntermediateField K D) [NumberField F] [DecidableEq F]
      [FiniteDimensional K F] [IsGalois K F],
    ∃ (φ : ∀ i, (M i).A.pointsOver F →+ Point ((markedShort (g₂ i) (g₃ i)).baseChange F))
      (u : ∀ i : Option S × Fin 2, ℂ →+ (((markedShort (g₂ i.1) (g₃ i.1)).baseChange F).baseChange ℂ).Point)
      (ρC : ∀ i, (M i).A.pointsOver ℂ ≃+ Point (((markedShort (g₂ i) (g₃ i)).baseChange F).baseChange ℂ)),
      (∀ i, Function.Injective (φ i)) ∧
      (∀ i, Function.Surjective (φ i)) ∧
      (∀ i (g : F ≃ₐ[K] F) y, φ i (g • y) = Point.map (W' := (fun a : Option S => markedShort (g₂ a) (g₃ a)) i) g.toAlgHom (φ i y)) ∧
      (∀ i t, (E i).S t ≠ 0 → ∃ h, u i t = Point.some ((E i).X t) ((E i).Y t / 2) h) ∧
      (∀ i z, (E i).S z = 0 ↔ u i z = 0) ∧
      (∀ i z, u i z = bettiPointCast (bettiComplexEq ((fun a : Option S => markedShort (g₂ a) (g₃ a)) i.1) F D) ((betti i.1).exp z)) ∧
      (∀ i z x y h, φ i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (M i).e ⁻¹ᵁ Q484.Projection.ProjectiveChart.U K 2,
        pivotRatios (M i).e 2 z hy = ![x,y,1]) ∧
      (∀ i y, ρC i (restrictPoints (M i).A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) y) =
      complexPointEmbedding ((fun a : Option S => markedShort (g₂ a) (g₃ a)) i) F (φ i y)) ∧
      (∀ (i : Option S × Fin 2) z, ρC i.1 ((R i.1).projC z) = u i z) := by
  intro F _ _ _ _
  choose φ inj cast eqv compatF surj using fun i =>
    manyPairAffineDescend (M i) (markedShort (g₂ i) (g₃ i)) (b i) (hb i) (compat i) F
  obtain ⟨u,aff,zeroes,huC,ρC,hcast,hproj⟩ :=
    manyPairComplexChange M g₂ g₃ R betti E hS hX hY uD b ha hz hexp hcD F φ cast
  exact ⟨φ,u,ρC,inj,surj,eqv,aff,zeroes,huC,compatF,hcast,hproj⟩
#print axioms manyPairRealModels
end Q484.JointCrystal

