import Q484.HeightFull.ActionArchFamily
import Q484.HeightComplex.RankArchGround
import Q484.HeightComplex.RankArchOrigin
import Q484.HeightComplex.RankArchBase
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open Q484.AddGraph Q484.Height.MarkedProjection Q484.Crystal Q484.Division Q484.Curve Q484.Main
open scoped CategoryTheory.MonObj Classical
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (g₂ g₃ : K)
variable [((markedShort g₂ g₃)).IsElliptic]
    [GrpObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)] [IsCommMonObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)]
    [Smooth (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom] [GeometricallyConnected (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom]


theorem actionArchCommon :
    let A := vectorCubicAbelianClassical ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆ (vectorCubicConnected ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)
    let e : A.variety.left ⟶ space (Fin 3) K := vectorCubicEmbedding ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆
    IsClosedImmersion e ∧ e ≫ projection (Fin 3) K = A.variety.hom ∧
    ∀ (_ : ActionBostClass A)
      (family : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ; ∃ r : VectorArchInput (A:=A) e (markedShort g₂ g₃), ∀ z, r.S z ≠ 0 →
         HasDerivAt (fun w => deriv r.S w / r.S w) (-(⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP z) z),
      ∃ φ₀ : A.points →+ (markedShort g₂ g₃).Point,
      Function.Injective φ₀ ∧ Function.Surjective φ₀ ∧
      (∀ z x y h, φ₀ z = .some x y h →
        ∃ hy : (markedSelfEquiv A.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K 2,
          pivotRatios e 2 (markedSelfEquiv A.variety z) hy = ![x,y,1]) ∧
      ∃ E : VectorExtension A, E.universal ∧ E.degree = 1 ∧
      VectorAffineModel (A:=A) e ![0,0,0,((markedShort g₂ g₃)).a₄,((markedShort g₂ g₃)).a₆] ∧
      ∃ (t : ∀ k, standardObject A e k ⟶ E.total) (c : Fin E.degree → K) (k : Fin E.degree),
        (∀ i, t i ≫ E.projection = standardMap A e i) ∧ c k ≠ 0 ∧
        VectorArchReadout e E t c k ∧
        Nonempty (∀ σ : K →+* ℂ, letI : Algebra K ℂ := σ.toAlgebra; MarkedArchClassical E e t (c k) g₂) ∧
        letI := markedArchElliptic g₂ g₃;
        ∃ data : MarkedArchClassical E e t (c k) g₂,
      Function.Injective data.Λ ∧
      ∃ period : PeriodPair, (∀ z, data.S z = 0 ↔ z ∈ period.lattice) ∧
      0 < (data.periods.a / data.periods.b).im ∧
      data.X = FW.wp data.periods ∧
      (∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z) ∧
      (∀ z w, E.project _ (data.expV (z,w)) = data.projC z) ∧
    ∃ u : A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point,
    (∀ y : A.pointsOver ℂ,
      ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j) ∧
    let proj := (markedTransport (markedComplexCurve (F:=K) g₂ g₃)).toAddMonoidHom.comp
      (u.toAddMonoidHom.comp data.projC)
    (∀ z, data.S z ≠ 0 → ∃ h, proj z = .some (data.X z) (data.Y z/2) h) ∧
    (∀ z, data.S z = 0 ↔ proj z = 0) ∧
    (∀ z, proj z = 0 ↔ ∃ a, data.Λ a = z) ∧ Function.Surjective proj ∧
    ∃ (lg : (markedShort g₂ g₃).Point → ℂ) (D : SigmaExtension (markedShort g₂ g₃).Point K),
      (∀ a, proj (lg a) = markedMapPoint (algebraMap K ℂ) g₂ g₃ a) ∧
      ∀ a b c, algebraMap K ℂ ((D.μ a b c).toMul : K) =
        sigmaMultiply data.S (lg a) (lg b) (lg c) := by
  intro A e
  obtain ⟨closed,he,produce⟩ := actionArchFamily g₂ g₃
  refine ⟨closed,he,?_⟩
  intro classification family
  obtain ⟨φ₀,inj₀,sur,compat₀⟩ := rankArchGround g₂ g₃ he family
  exact ⟨φ₀,inj₀,sur,compat₀,produce classification family⟩
#print axioms actionArchCommon
end Q484.HeightFull

