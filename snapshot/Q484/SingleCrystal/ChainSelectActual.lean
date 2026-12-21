import Q484.SingleCrystal.ChainSelectNormalized
import Q484.SingleCrystal.ChainSelectEquiv
import Q484.SingleCrystal.ChainSigmaSectionCast
import Q484.JointCrystal.CurveComplexPresentation
namespace Q484.JointCrystal
open Q484.HeightFull Q484.JointCrystal WeierstrassCurve.Affine
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open Q484.Curve Q484.Main
open scoped CategoryTheory.MonObj Classical
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K] (g₂ g₃ : K)
variable [((markedShort g₂ g₃)).IsElliptic]
    [GrpObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)] [IsCommMonObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)]
    [Smooth (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom] [GeometricallyConnected (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom]


theorem chainSelectActual [Algebra K ℂ] [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).IsElliptic]
    (D : Type) [Field D] [CharZero D] [Algebra K D] [Algebra D ℂ]
    [IsScalarTower K D ℂ] [IsAlgClosed D] [DecidableEq D] :
    let A := vectorCubicAbelianClassical ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆ (vectorCubicConnected ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)
    let e : A.variety.left ⟶ space (Fin 3) K := vectorCubicEmbedding ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆
    ∀ (_ : ActionBostClass A)
      (input : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ;
        ∃ r : VectorArchInput (A:=A) e (markedShort g₂ g₃), ∀ z, r.S z ≠ 0 →
          HasDerivAt (fun w => deriv r.S w / r.S w)
            (-(⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP z) z),
      ∃ M : ManyNodeVectorModel K,
        M.A = A ∧ HEq M.e e ∧ Set.range M.e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) ∧
        M.E.universal ∧ M.E.degree = 1 ∧
        Nonempty (∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M.E M.e M.s M.c g₂) ∧
      ∃ data : MarkedArchClassical M.E M.e M.s M.c g₂,
        Function.Injective data.Λ ∧ 0 < (data.periods.a / data.periods.b).im ∧ data.X = FW.wp data.periods ∧
        (∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z) ∧
      ∃ uK : M.A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point,
        (∀ y : M.A.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
          tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = uK y ∧
          ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ M.e) i),
            ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ M.e) i hi j) ∧
      ∃ u : M.A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange D).baseChange ℂ).Point,
        ∃ b : M.A.pointsOver D ≃+ Point ((markedShort g₂ g₃).baseChange D),
        (letI := weierstrassAction (markedShort g₂ g₃) D
         ∀ (g : D ≃ₐ[K] D) z, b (g • z) = g • b z) ∧
        (∀ z x y h, b z = .some x y h →
          ∃ hy : z.toMul.left (⊥ : PrimeSpectrum D) ∈ M.e ⁻¹ᵁ U K 2,
            pivotRatios M.e 2 z hy = ![x,y,1]) ∧
        ∃ d : CurveBetti (markedShort g₂ g₃) D,
        d.Λ = data.Λ ∧
        (∀ z, data.S z ≠ 0 → ∃ h, d.exp z = .some (data.X z) (data.Y z/2) h) ∧
        (∀ z, data.S z = 0 ↔ d.exp z = 0) ∧
        (∀ z, d.exp z = u (data.projC z)) ∧
        u = uK.trans ((markedTransport (markedComplexCurve (F:=K) g₂ g₃)).trans
          (markedTransport (markedComplexCurve (F:=D) g₂ g₃)).symm) ∧
        (∀ a, u (restrictPoints M.A.variety (fieldTowerArrow K D ℂ) a) =
            complexPointEmbedding (markedShort g₂ g₃) D (b a)) := by
  intro A e classification input
  obtain ⟨M,hA,he,image,univ,deg,family,data,inj,orient,wp,hz,uK,rep,u,v,aff,ker,sur,law,move⟩ :=
    chainSelectNormalized g₂ g₃ D classification input
  obtain ⟨b,hb,compat⟩ := chainSelectEquiv (D:=D) M g₂ g₃ image uK rep
  refine ⟨M,hA,he,image,univ,deg,family,data,inj,orient,wp,hz,uK,rep,u,b,hb,compat,?_⟩
  let d := curveAnalyticBetti (markedShort g₂ g₃) M.A b u v data.Λ sur inj ker
  have zeros (z) : data.S z = 0 ↔ v z = 0 := by rw [data.hz,data.exactness,ker]
  refine ⟨d,rfl,aff,zeros,law,move,?_⟩
  obtain ⟨ρ,hρ,cast⟩ := M.chainSigmaSectionCast data g₃ b.toAddMonoidHom b.injective compat
    v sur aff zeros
  have eq : u = ρ := by
    ext y
    obtain ⟨z,rfl⟩ := data.onto y
    exact (law z).symm.trans (hρ z).symm
  rw [eq]
  exact cast
#print axioms chainSelectActual
end Q484.JointCrystal
