import Q484.JointCrystal.ManyPairAffineFamily
import Q484.JointCrystal.PairRealTransportN7

open CategoryTheory AlgebraicGeometry Q484.Readout
namespace Q484.JointCrystal
open Q484.Height Q484.Height.SigmaPeriods Q484.Height.MarkedProjection Q484.Quant
open Q484.HeightFull Q484.Mixed MvPolynomial Q484.Geometry WeierstrassCurve.Affine
open Q484.Arch Q484.Smooth Q484.Crystal Q484.Upper Q484.General Q484.Stopping
open Q484.AddSection Q484.AddGraph Q484.MovingCompare
open Q484.Division Q484.AddChange Q484.Projection.ProjectiveChart
open scoped Classical CategoryTheory.MonObj
attribute [local instance] sectionAlgebra weierstrassAction
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
variable {S L Ω : Type} [Fintype S] [DecidableEq S] [Field L] [NumberField L]
    [Field Ω] [Algebra L Ω] [IsGalois L Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {d N : ℕ} [NeZero N]
local notation "Lab" => (fun _ : Option S × Fin 2 => Empty)

theorem pairRealDecodeN7
    (M : Option S → ManyNodeVectorModel L) (E : Option S → WeierstrassCurve.Affine L)
    (b : ∀ i, (M i).A.pointsOver Ω ≃+ Point ((E i).baseChange Ω))
    (hb : ∀ i (g : Ω ≃ₐ[L] Ω) z, b i (g • z) = g • b i z)
    (compat : ∀ i z x y h, b i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum Ω) ∈ (M i).e ⁻¹ᵁ U L 2,
        pivotRatios (M i).e 2 z hy = ![x,y,1])
    (betti : ∀ i, CurveBetti (E i) Ω)
    (F : IntermediateField L Ω) [Normal L F] [DecidableEq F] [NumberField F]
    (h : Fin d ≃ Q484.CrystalFull.Letter S)
    (ρ : (F ≃ₐ[L] F) →* CoordinateAut (Q484.CrystalFull.Letter S) N)
    (decode : ∀ (g : Ω ≃ₐ[L] Ω) x i t, manyNodeDecode betti N (ρ (g.restrictNormal F) x) i t =
      torsionTranslate N g (manyNodeDecode betti N x i t)) :
    ∃ (β : ∀ i, killedBy N ((M i).A.pointsOver F) ≃+ ZMod N × ZMod N)
      (φ : ∀ i, (M i).A.pointsOver F →+ Point ((E i).baseChange F))
      (q : ∀ i, killedBy N ((E i).baseChange F).Point → killedBy N ((M i).A.pointsOver F))
      (Q : (Fin d → ZMod N) → ManyNodePoints E F N),
      (∀ i, Function.Injective (φ i)) ∧
      (∀ i p, φ i (q i p).val = p.val) ∧
      (∀ i y, Point.map (W' := E i) (IsScalarTower.toAlgHom L F Ω) (φ i y) =
        b i (towerPoints L F Ω (M i).A.variety y)) ∧
      (∀ i (g : F ≃ₐ[L] F) y, φ i (g • y) = Point.map (W' := E i) g.toAlgHom (φ i y)) ∧
      (∀ i z x y a, φ i z = .some x y a →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (M i).e ⁻¹ᵁ U L 2,
          pivotRatios (M i).e 2 z hy = ![x,y,1]) ∧
      (∀ i, Function.Surjective (φ i)) ∧
      (∀ y i j, Point.map (W' := E i) (IsScalarTower.toAlgHom L F Ω) (Q y i j).val =
        (manyNodeDecode betti N (y ∘ h.symm) i j).val) ∧
      ∀ (g : F ≃ₐ[L] F) {T : Type}
        (W : Fin d → Unit × P Lab → MvPolynomial (Unit × P Lab) L)
        (polys : T → MvPolynomial (Unit × P Lab) L) (J : ℕ),
      let B := manyPairVectorFamily M E β q Q
      let π := pairOrbitPermN7 (Equiv.refl (Fin d → ZMod N)) (manyNodeBoxMatrix N h (ρ g))
      let Z := fun u => productJet J (fun z => jetAtPoint (denom Lab) W polys
        (point (manyPairValid Q z) (manyPairValues Q B z)) u)
      ∀ u, (Z u).map g = (Z u).submatrix (productPerm d J π) (productPerm d J π) := by
  obtain ⟨β,φ,q,inj,hq,cast,he,pivot,surj⟩ :=
    manyPairAffineFamily M E b hb compat betti N F ρ decode
  obtain ⟨Q,hQ,hp⟩ := manyPairPoints betti N F ρ decode h
  refine ⟨β,φ,q,Q,inj,hq,cast,he,pivot,surj,hQ,?_⟩
  intro g T W polys J
  exact pairRealTransportN7 M E β φ inj q hq Q he h ρ hp g W polys J

#print axioms pairRealDecodeN7
end Q484.JointCrystal
