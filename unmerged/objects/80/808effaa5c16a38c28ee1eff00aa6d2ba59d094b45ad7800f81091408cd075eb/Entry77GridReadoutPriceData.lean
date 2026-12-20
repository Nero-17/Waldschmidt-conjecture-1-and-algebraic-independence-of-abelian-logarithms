import Q484.Katz.Entry77GridReadoutPivot
import Q484.HeightFull.MarkedArchNormalizedAt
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
variable [E.IsElliptic]
    [GrpObj (vectorCubic ((markedShort (E.c₄/12) (E.c₆/216))).a₄ ((markedShort (E.c₄/12) (E.c₆/216))).a₆)] [IsCommMonObj (vectorCubic ((markedShort (E.c₄/12) (E.c₆/216))).a₄ ((markedShort (E.c₄/12) (E.c₆/216))).a₆)]
    [Smooth (vectorCubic ((markedShort (E.c₄/12) (E.c₆/216))).a₄ ((markedShort (E.c₄/12) (E.c₆/216))).a₆).hom] [GeometricallyConnected (vectorCubic ((markedShort (E.c₄/12) (E.c₆/216))).a₄ ((markedShort (E.c₄/12) (E.c₆/216))).a₆).hom]

theorem entry77GridReadoutPriceData [Algebra K ℂ] :
    letI := entry75ShortElliptic E
    let A := vectorCubicAbelianClassical ((markedShort (E.c₄/12) (E.c₆/216))).a₄ ((markedShort (E.c₄/12) (E.c₆/216))).a₆ (vectorCubicConnected ((markedShort (E.c₄/12) (E.c₆/216))).a₄ ((markedShort (E.c₄/12) (E.c₆/216))).a₆)
    let e : A.variety.left ⟶ space (Fin 3) K := vectorCubicEmbedding ((markedShort (E.c₄/12) (E.c₆/216))).a₄ ((markedShort (E.c₄/12) (E.c₆/216))).a₆
    ∀ (_ : Q484.Rank.BostDimension A)
      (family : ∀ σ : K →+* ℂ, letI := σ.toAlgebra;
        letI := vectorArchShortElliptic (E.c₄/12) (E.c₆/216) σ;
        ∃ r : VectorArchInput (A:=A) e (markedShort (E.c₄/12) (E.c₆/216)), ∀ z, r.S z ≠ 0 →
          HasDerivAt (fun w => deriv r.S w / r.S w) (-(⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP z) z)
      (D : Type) [Field D] [CharZero D] [Algebra K D] [Algebra D ℂ]
      [IsScalarTower K D ℂ] [DecidableEq D],
      ∃ a : Entry77GridReadout K D E, a.M.A = A ∧ a.M.E.universal ∧
        (∀ z x y h, a.aff z = .some x y h →
          ∃ hy : z.toMul.left (⊥ : PrimeSpectrum D) ∈ a.M.e ⁻¹ᵁ U K 2,
            pivotRatios a.M.e 2 z hy = ![x,y,1]) ∧
        let M := a.M
        Nonempty (∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra;
          MarkedArchClassical M.E M.e M.s M.c (E.c₄/12)) := by
  intro A e cl family D _ _ _ _ _ _
  letI := entry75ShortElliptic E
  let W := markedShort (E.c₄/12) (E.c₆/216)
  letI : ((W.baseChange K).baseChange ℂ).IsElliptic := entry77GridShortBase (F:=K) (K:=ℂ) E
  letI : (W.baseChange D).IsElliptic := ⟨by
    change IsUnit (W.map (algebraMap K D)).Δ
    rw [WeierstrassCurve.map_Δ]
    exact W.isUnit_Δ.map _⟩
  letI : ((W.baseChange D).baseChange ℂ).IsElliptic := entry77GridShortBase (F:=D) (K:=ℂ) E
  obtain ⟨r,norm⟩ := vectorArchNormalizedAt (A:=A) e W
    (vectorArchShortElliptic (E.c₄/12) (E.c₆/216)) family
  exact entry77GridReadoutPivot E D cl
    (vectorArchNormalizedInputs (A:=A) e W (vectorArchShortElliptic (E.c₄/12) (E.c₆/216)) family) r norm
#print axioms entry77GridReadoutPriceData
end Q484.Katz


