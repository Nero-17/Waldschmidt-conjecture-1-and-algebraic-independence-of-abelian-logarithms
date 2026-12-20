import Q484.JointCrystal.ManyPairAffineDescend
import Q484.JointCrystal.ManyPairActualBasis
open CategoryTheory AlgebraicGeometry Q484.Readout
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry Q484.Division Q484.AddChange Q484.Projection.ProjectiveChart WeierstrassCurve.Affine
open Q484.General Q484.Upper Q484.Stopping Q484.Crystal
open scoped Classical CategoryTheory.MonObj
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] sectionAlgebra weierstrassAction
variable {K Ω S : Type} [Fintype S] [DecidableEq S] [Field K] [NumberField K] [Field Ω]
  [Algebra K Ω] [IsGalois K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
theorem manyPairAffineFamily (M : Option S → ManyNodeVectorModel K)
    (W : Option S → WeierstrassCurve.Affine K)
    (b : ∀ i, (M i).A.pointsOver Ω ≃+ Point ((W i).baseChange Ω))
    (hb : ∀ i (g : Ω ≃ₐ[K] Ω) z, b i (g • z) = g • b i z)
    (compat : ∀ i z x y h, b i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum Ω) ∈ (M i).e ⁻¹ᵁ U K 2, pivotRatios (M i).e 2 z hy = ![x,y,1])
    (betti : ∀ i, CurveBetti (W i) Ω) (N : ℕ) [NeZero N]
    (F : IntermediateField K Ω) [Normal K F] [DecidableEq F]
    (ρ : (F ≃ₐ[K] F) →* CoordinateAut (Q484.CrystalFull.Letter S) N)
    (decode : ∀ (g : Ω ≃ₐ[K] Ω) x i t, manyNodeDecode betti N (ρ (g.restrictNormal F) x) i t =
      torsionTranslate N g (manyNodeDecode betti N x i t)) :
    ∃ (β : ∀ i, killedBy N ((M i).A.pointsOver F) ≃+ ZMod N × ZMod N)
      (φ : ∀ i, (M i).A.pointsOver F →+ Point ((W i).baseChange F))
      (q : ∀ i, killedBy N ((W i).baseChange F).Point → killedBy N ((M i).A.pointsOver F)),
      (∀ i, Function.Injective (φ i)) ∧
      (∀ i p, φ i (q i p).val = p.val) ∧
      (∀ i y, Point.map (W' := W i) (IsScalarTower.toAlgHom K F Ω) (φ i y) =
        b i (towerPoints K F Ω (M i).A.variety y)) ∧
      (∀ i (g : F ≃ₐ[K] F) y, φ i (g • y) = Point.map (W' := W i) g.toAlgHom (φ i y)) ∧
      (∀ i z x y h, φ i z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (M i).e ⁻¹ᵁ U K 2, pivotRatios (M i).e 2 z hy = ![x,y,1]) ∧
      (∀ i, Function.Surjective (φ i)) := by
  choose φ inj cast eqv compatF surj using fun i => manyPairAffineDescend (M i) (W i) (b i) (hb i) (compat i) F
  obtain ⟨β,q,hq⟩ := manyPairActualBasis betti N F ρ decode M φ inj surj
  exact ⟨β,φ,q,inj,hq,cast,eqv,compatF,surj⟩
#print axioms manyPairAffineFamily
end Q484.JointCrystal
