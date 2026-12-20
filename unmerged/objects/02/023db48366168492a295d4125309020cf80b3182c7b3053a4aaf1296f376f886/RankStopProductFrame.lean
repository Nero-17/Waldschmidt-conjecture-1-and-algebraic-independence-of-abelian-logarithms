import Q484.HeightFull.RankStopProductDense
import Q484.HeightFull.RankStopFrameFixed
import Q484.HeightFull.RankArchChosenGalois
import Q484.HeightComplex.RankArchAffGiven
import Q484.HeightFull.TowerDivision
import Q484.HeightFull.RankStopProductDetect

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height Q484.Rank Q484.Readout
open Q484.AddGraph Q484.Curve Q484.Main WeierstrassCurve.Affine Q484.HeightFull.ProductBase
open scoped CategoryTheory.MonObj Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L] [Algebra K L]
    [algC : Algebra K ℂ] [Algebra L ℂ] [IsAlgClosed L] [Algebra.IsAlgebraic K L] {A : AbelianVariety K}
    {I : Type} [Fintype I] [DecidableEq I]
    (W : WeierstrassCurve.Affine ℤ) (hW : W.Δ ≠ 0)
local notation "Es" => markedShort (algebraMap ℚ K ((W.c₄ : ℚ)/12)) (algebraMap ℚ K ((W.c₆ : ℚ)/216))
local notation "El" => Point ((Es).baseChange L)

include algC in
theorem rankStopProductFrame [(Es).IsElliptic]
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (φ₀ : A.points →+ (Es).Point) (inj₀ : Function.Injective φ₀) (sur : Function.Surjective φ₀)
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : (markedSelfEquiv A.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 (markedSelfEquiv A.variety z) hy = ![x,y,1])
    (identify : A.pointsOver L ≃+ El)
    (compatL : ∀ z x y h, identify z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K 2, pivotRatios e 2 z hy = ![x,y,1])
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (m : ℕ)
    (ind : LinearIndependent ℤ (fun i => rankFrameImage W hW K (m • P i)))
    (exp : ℂ →+ Point (((Es).baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
    (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
    (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
    (classification :
      (∀ (d : A.pointsOver L →+ A.pointsOver L) (u : A.variety ⟶ A.variety),
        (∀ y, (d y).toMul = y.toMul ≫ u) → ∃ n : ℤ, ∀ y, d y = n • y) ∨
      ∃ (θ c : El →+ El) (t d : ℤ) (σ : L →+* L), t^2 - 4*d ≠ 0 ∧
        (∀ y, θ (θ y) = t • θ y - d • y) ∧ Function.Injective c ∧
        (∀ y, markedX (c y) = σ (markedX y)) ∧ (∀ y, markedY (c y) = σ (markedY y)) ∧
        (∀ y, c (θ y) = t • c y - θ (c y)) ∧
        ∀ (f : A.pointsOver L →+ A.pointsOver L) (u : A.variety ⟶ A.variety),
          (∀ y, (f y).toMul = y.toMul ≫ u) →
          ∃ a b : ℤ, ∀ y, identify (f y) = a • identify y + b • θ (identify y))
    (sub : ∀ B : AbelianVariety K, letI := ProductBase.baseTopology B L
      ∀ H : AddSubgroup (B.pointsOver L), IsClosed (H : Set (B.pointsOver L)) →
        IsConnected (H : Set (B.pointsOver L)) →
        (∀ σ : L ≃ₐ[K] L, ∀ y ∈ H, σ • y ∈ H) →
        ∃ (C : AbelianVariety K) (i : C.variety ⟶ B.variety) (_ : IsMonHom i),
          IsClosedImmersion i.left ∧ (mapFieldPoints (L:=L) i).range = H)
    (polar : ∀ (B C : AbelianVariety K) (i : C.variety ⟶ B.variety) [IsMonHom i],
        IsClosedImmersion i.left → ∃ (r : B.variety ⟶ C.variety) (_ : IsMonHom r) (n : ℕ),
          0 < n ∧ i ≫ r = C.multiplication (n:ℤ))
    (division : ∀ (B : AbelianVariety K) (R : B.points),
      DenseRange (fun n : ℤ => pointSupport B.variety (n • R).toMul) → CD17 B R L) :
    let marks := fun i => rankFrameImage W hW K (m • P i)
    ∃ (B : AbelianVariety K) (R : B.points) (coord : B.pointsOver L ≃+ (I → El)),
      (∀ g : L ≃ₐ[K] L, ∀ y : B.pointsOver L, ∀ i,
        coord (g • y) i = Point.map (W' := Es) g.toAlgHom (coord y i)) ∧
      (∀ i, coord (B.extend L R) i = weierstrassBasePoint (Es) L (marks i)) ∧
      DenseRange (fun n : ℤ => pointSupport B.variety (n • R).toMul) ∧ CD17 B R L := by
  intro marks
  choose x hx using fun i => sur (marks i)
  have base (i) : identify (A.extend L (x i)) = weierstrassBasePoint (Es) L (marks i) := by
    rw [← hx i]
    exact rankArchAffGiven e _ _ φ₀ inj₀ compat₀ identify compatL (x i)
  obtain ⟨B,π,hπ,⟨h⟩⟩ := existsAbelianPower A I
  obtain ⟨coord,gal,hcoord⟩ := rankStopProduct A B π h x (Es) marks identify
    (rankArchChosenGalois e (Es) identify compatL) base
  have div (n : ℕ) (hn : 0 < n) : Function.Surjective (fun z : B.pointsOver L => n • z) := by
    intro y
    choose q hq using fun i => divisionOfPeriods (Es) exp Λ hexp hinj exactness n hn (coord y i)
    refine ⟨coord.symm q,coord.injective ?_⟩
    change coord (n • coord.symm q) = _
    rw [map_nsmul,coord.apply_symm_apply]
    exact funext hq
  have dense := rankStopProductDense A B π h x (Es) marks identify base ind (by
    rcases classification with hnc | ⟨θ,c,t,d,σ,disc,norm,inj,hx',hy',conj,cm⟩
    · exact Or.inl hnc
    · exact Or.inr ⟨θ,c,t,d,disc,norm,
        fun i => rankStopFrameFixed W hW K L σ c inj hx' hy' (m • P i),conj,cm⟩)
    (rankStopProductDetect B L div (sub B) (polar B))
  exact ⟨B,_,coord,gal,hcoord,dense,division B _ dense⟩

#print axioms rankStopProductFrame
end Q484.HeightFull
