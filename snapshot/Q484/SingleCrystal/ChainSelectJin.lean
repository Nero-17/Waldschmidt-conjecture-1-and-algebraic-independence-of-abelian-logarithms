import Q484.SingleCrystal.ChainSelectActual
import Q484.HeightFull.ActionJinElim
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
attribute [local instance] ActionJinModel.group ActionJinModel.comm
theorem chainSelectJin [Algebra K ℂ] [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).IsElliptic]
    (D : Type) [Field D] [CharZero D] [Algebra K D] [Algebra D ℂ]
    [IsScalarTower K D ℂ] [IsAlgClosed D] [DecidableEq D]
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (fm : ActionJinClassification jin)
    (arch : ∀ [GrpObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)] [IsCommMonObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)]
    [Smooth (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom] [GeometricallyConnected (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom],
    let A := vectorCubicAbelianClassical ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆ (vectorCubicConnected ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)
    let e : A.variety.left ⟶ space (Fin 3) K := vectorCubicEmbedding ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆
    ∀ (i : jin.X ≅ A.variety), IsMonHom i.hom → IsMonHom i.inv →
      i.hom.left ≫ e = jin.i →
      ∀ σ : K →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ;
        ∃ r : VectorArchInput (A:=A) e (markedShort g₂ g₃), ∀ z, r.S z ≠ 0 →
          HasDerivAt (fun w => deriv r.S w / r.S w)
            (-(⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP z) z) :
      ∃ M : ManyNodeVectorModel K,
        (∃ i : jin.X ≅ M.A.variety, IsMonHom i.hom ∧ IsMonHom i.inv ∧ i.hom.left ≫ M.e = jin.i) ∧ Set.range M.e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) ∧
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
  obtain ⟨g,c,s,h,cl,i,hi,hi',he⟩ := actionJinExists jin fm
  obtain ⟨M,hA,hem,rest⟩ := chainSelectActual g₂ g₃ D cl (arch i hi hi' he)
  refine ⟨M,?_,rest⟩
  have transfer (A B : AbelianVariety K) (e : A.variety.left ⟶ space (Fin 3) K)
      (f : B.variety.left ⟶ space (Fin 3) K) (eq : A = B) (eq' : HEq e f)
      (j : jin.X ≅ B.variety) (hj : IsMonHom j.hom) (hj' : IsMonHom j.inv)
      (hf : j.hom.left ≫ f = jin.i) :
      ∃ k : jin.X ≅ A.variety, IsMonHom k.hom ∧ IsMonHom k.inv ∧ k.hom.left ≫ e = jin.i := by
    subst B
    have hfe : e = f := eq_of_heq eq'
    exact ⟨j,hj,hj',by rw [hfe,hf]⟩
  exact transfer M.A _ M.e _ hA hem i hi hi' he
#print axioms chainSelectJin
end Q484.JointCrystal
