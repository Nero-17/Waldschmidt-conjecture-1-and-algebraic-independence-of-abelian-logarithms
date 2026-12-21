import Q484.HeightFull.RankArchOriginal
import Q484.HeightFull.VectorCubicPresentation
import Q484.HeightComplex.MarkedSelfEquiv
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open Q484.AddGraph Q484.Height.MarkedProjection Q484.Crystal Q484.Division Q484.Curve Q484.Main
open scoped CategoryTheory.MonObj Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (g₂ g₃ : K)
variable [((markedShort g₂ g₃)).IsElliptic]
    [GrpObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)] [IsCommMonObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)]
    [Smooth (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom] [GeometricallyConnected (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom]


theorem rankArchGround :
    let A := vectorCubicAbelianClassical ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆ (vectorCubicConnected ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)
    let e : A.variety.left ⟶ space (Fin 3) K := vectorCubicEmbedding ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆

    ∀ (he : e ≫ projection (Fin 3) K = A.variety.hom)
      (family : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ; ∃ r : VectorArchInput (A:=A) e (markedShort g₂ g₃), ∀ z, r.S z ≠ 0 →
         HasDerivAt (fun w => deriv r.S w / r.S w) (-(⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP z) z),

    ∃ φ₀ : A.points →+ (markedShort g₂ g₃).Point,
      Function.Injective φ₀ ∧ Function.Surjective φ₀ ∧
      ∀ z x y h, φ₀ z = .some x y h →
        ∃ hy : (markedSelfEquiv A.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K 2,
          pivotRatios e 2 (markedSelfEquiv A.variety z) hy = ![x,y,1] := by
  intro A e he family
  letI : IsClosedImmersion e := (rankArchOriginal g₂ g₃).1
  letI := markedArchElliptic g₂ g₃
  obtain ⟨r,_⟩ := vectorArchNormalizedAt (A:=A) e (markedShort g₂ g₃)
    (vectorArchShortElliptic g₂ g₃) family
  let W := markedShort g₂ g₃
  letI : (W.baseChange K).IsElliptic := by
    change (markedShort g₂ g₃).IsElliptic
    infer_instance
  let C := ((W.baseChange K).baseChange ℂ).toProjective
  have ha : C.a₁ = 0 := by simp [C,W,WeierstrassCurve.baseChange,WeierstrassCurve.map,markedShort]
  have hb : C.a₂ = 0 := by simp [C,W,WeierstrassCurve.baseChange,WeierstrassCurve.map,markedShort]
  have hc : C.a₃ = 0 := by simp [C,W,WeierstrassCurve.baseChange,WeierstrassCurve.map,markedShort]
  have ker : ∀ z, r.exp z = 0 ↔ ∃ v, vectorLatticeMap r.a r.b v = z := by
    intro z
    rw [r.kernel,PeriodPair.mem_lattice]
    constructor
    · rintro ⟨m,n,h⟩
      exact ⟨(m,n),h⟩
    · rintro ⟨⟨m,n⟩,h⟩
      exact ⟨m,n,h⟩
  obtain ⟨b,_,rep,_,_,_⟩ := vectorCubicPresentation (A:=A) (F:=K) e W he
    (vectorCubicClosed _ _).2.2.1 rfl rfl rfl (vectorCubicLaw e C ha hb hc r.coord)
    r.exp _ r.surj (vectorLatticeMap_injective r.a r.b r.hi) ker
  let φ := (markedSelfEquiv A.variety).trans b
  refine ⟨φ.toAddMonoidHom,φ.injective,φ.surjective,?_⟩
  intro z x y h eq
  obtain ⟨hy,hx,hy'⟩ := (vectorCubicRepChart e b rep).1 (markedSelfEquiv A.variety z) x y h eq
  refine ⟨hy,?_⟩
  funext j
  fin_cases j
  · exact hx
  · exact hy'
  · change pivotRatios e 2 (markedSelfEquiv A.variety z) hy 2 = 1
    unfold pivotRatios
    rw [ratio_diag,map_one,map_one,map_one]

#print axioms rankArchGround
end Q484.HeightFull
