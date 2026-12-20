import Q484.Katz.Entry77GridAxisBase
import Q484.Katz.Entry77Rep
namespace Q484.Katz
open Q484.HeightFull Q484.JointCrystal WeierstrassCurve.Affine
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open Q484.Readout
open scoped CategoryTheory.MonObj Classical
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K)
variable [((markedShort (E.c₄/12) (E.c₆/216))).IsElliptic]
    [GrpObj (vectorCubic ((markedShort (E.c₄/12) (E.c₆/216))).a₄ ((markedShort (E.c₄/12) (E.c₆/216))).a₆)] [IsCommMonObj (vectorCubic ((markedShort (E.c₄/12) (E.c₆/216))).a₄ ((markedShort (E.c₄/12) (E.c₆/216))).a₆)]
    [Smooth (vectorCubic ((markedShort (E.c₄/12) (E.c₆/216))).a₄ ((markedShort (E.c₄/12) (E.c₆/216))).a₆).hom] [GeometricallyConnected (vectorCubic ((markedShort (E.c₄/12) (E.c₆/216))).a₄ ((markedShort (E.c₄/12) (E.c₆/216))).a₆).hom]


theorem entry77GridReadoutPivot [Algebra K ℂ] [(((markedShort (E.c₄/12) (E.c₆/216)).baseChange K).baseChange ℂ).IsElliptic]
    (D : Type) [Field D] [CharZero D] [Algebra K D] [Algebra D ℂ]
    [IsScalarTower K D ℂ] [DecidableEq D] [((markedShort (E.c₄/12) (E.c₆/216)).baseChange D).IsElliptic]
    [(((markedShort (E.c₄/12) (E.c₆/216)).baseChange D).baseChange ℂ).IsElliptic] :
    let A := vectorCubicAbelianClassical ((markedShort (E.c₄/12) (E.c₆/216))).a₄ ((markedShort (E.c₄/12) (E.c₆/216))).a₆ (vectorCubicConnected ((markedShort (E.c₄/12) (E.c₆/216))).a₄ ((markedShort (E.c₄/12) (E.c₆/216))).a₆)
    let e : A.variety.left ⟶ space (Fin 3) K := vectorCubicEmbedding ((markedShort (E.c₄/12) (E.c₆/216))).a₄ ((markedShort (E.c₄/12) (E.c₆/216))).a₆
    ∀ (_ : Q484.Rank.BostDimension A)
      (input : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic (E.c₄/12) (E.c₆/216) σ;
        VectorArchInput (A:=A) e (markedShort (E.c₄/12) (E.c₆/216)))
      (r : VectorArchInput (A:=A) e (markedShort (E.c₄/12) (E.c₆/216))),
      (∀ z, r.S z ≠ 0 → HasDerivAt (fun w => deriv r.S w / r.S w)
        (-(⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP z) z) →
      ∃ a : Entry77GridReadout K D E, a.M.A = A ∧ a.M.E.universal ∧
        (∀ z x y h, a.aff z = .some x y h →
          ∃ hy : z.toMul.left (⊥ : PrimeSpectrum D) ∈ a.M.e ⁻¹ᵁ U K 2,
            pivotRatios a.M.e 2 z hy = ![x,y,1]) ∧
        let M := a.M
        Nonempty (∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra;
          MarkedArchClassical M.E M.e M.s M.c (E.c₄/12)) := by
  intro A e cl input r norm
  obtain ⟨M,eq,_,univ,deg,all,data,inj,orient,wp,hz,b,_,v,chart,ker,sur,_,_,_,_,compat⟩ :=
    entry77RepAxis (E.c₄/12) (E.c₆/216) D cl input r norm
  exact ⟨⟨M,deg,data,inj,orient,wp,hz,b,v,sur,ker,chart⟩,eq,univ,compat,all⟩
#print axioms entry77GridReadoutPivot
end Q484.Katz


