import Q484.HeightFull.ActionBostAll
import Q484.HeightFull.MarkedArchNormalizedAt
import Q484.HeightFull.VectorArchAll
import Q484.HeightComplex.RankArchLattice
import Q484.HeightFull.MarkedArchOrientedShared
import Q484.HeightFull.MarkedArchUni
import Q484.SingleCrystal.ChainVectorModel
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


theorem chainSelectNormalized [Algebra K ℂ] [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).IsElliptic]
    (D : Type) [Field D] [CharZero D] [Algebra K D] [Algebra D ℂ]
    [IsScalarTower K D ℂ] :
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
      ∃ (u : M.A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange D).baseChange ℂ).Point)
        (v : ℂ →+ (((markedShort g₂ g₃).baseChange D).baseChange ℂ).Point),
        (∀ z, data.S z ≠ 0 → ∃ h, v z = .some (data.X z) (data.Y z/2) h) ∧
        (∀ z, v z = 0 ↔ ∃ a, data.Λ a = z) ∧ Function.Surjective v ∧
        (∀ z, v z = u (data.projC z)) ∧
        u = uK.trans ((markedTransport (markedComplexCurve (F:=K) g₂ g₃)).trans
          (markedTransport (markedComplexCurve (F:=D) g₂ g₃)).symm) := by
  intro A e classification input
  obtain ⟨r,norm⟩ := vectorArchNormalizedAt (A:=A) e (markedShort g₂ g₃) (vectorArchShortElliptic g₂ g₃) input
  obtain ⟨cl,he,all⟩ := actionBostAll g₂ g₃
  letI : IsClosedImmersion e := cl
  obtain ⟨E,univ,deg,model,s,c,k,hs,hc,readout,⟨family⟩⟩ := all classification
    (vectorArchNormalizedInputs (A:=A) e (markedShort g₂ g₃) (vectorArchShortElliptic g₂ g₃) input)
  let M : ManyNodeVectorModel K := ⟨A,E,e,cl,he,s,hs,k,c k,hc,_,model⟩
  have image := (vectorCubicClosed (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆).2.2.1
  obtain ⟨data,orient,wp,_,_,_,hz,_,u,rep,aff,zeros,ker,sur,_⟩ :=
    markedArchOrientedShared E e he s deg c k hc readout g₂ g₃ image r norm
  let move := markedTransport (markedComplexCurve (F:=K) g₂ g₃)
  let back := (markedTransport (markedComplexCurve (F:=D) g₂ g₃)).symm
  let proj := move.toAddMonoidHom.comp (u.toAddMonoidHom.comp data.projC)
  have spec := markedArchUni g₂ g₃ proj aff zeros ker sur D
  exact ⟨M,rfl,HEq.rfl,image,univ,deg,⟨fun σ => family σ.toRingHom⟩,data,(rankArchLattice data).1,orient,wp,hz,u,rep,u.trans (move.trans back),
    back.toAddMonoidHom.comp proj,spec.1,spec.2.2.1,spec.2.2.2.1,(fun _ => rfl),rfl⟩
#print axioms chainSelectNormalized
end Q484.JointCrystal
