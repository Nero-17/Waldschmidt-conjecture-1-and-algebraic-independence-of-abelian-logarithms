import Q484.HeightFull.RankMilneClassification
import Q484.HeightFull.ActionSubSplit
import Q484.HeightFull.ActionPolarRetract
import Q484.HeightFull.ActionCDDivision

open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Crystal WeierstrassCurve.Affine Q484.Readout
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

theorem rankStopActualReferences {L K I : Type}
    [Field L] [NumberField L] [Algebra L ℂ] [Field K] [Algebra L K] [IsGalois L K]
    [IsAlgClosed K] [CharZero K] {A : AbelianVariety L}
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (τ : K →ₐ[L] ℂ) (g₂ g₃ : L) [(markedShort g₂ g₃).IsElliptic]
    (points : I → (markedShort g₂ g₃).Point)
    (hg₂ : ∃ a : ℚ, g₂ = algebraMap ℚ L a)
    (hg₃ : ∃ a : ℚ, g₃ = algebraMap ℚ L a)
    (hp : ∀ i, ∃ a b : ℚ, markedX (points i) = algebraMap ℚ L a ∧
      markedY (points i) = algebraMap ℚ L b)
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (identify : A.pointsOver K ≃+ ((markedShort g₂ g₃).baseChange K).Point)
    (compat : ∀ z x y h, identify z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (uniform : RankMilneRealUniformization)
    (descent : ActionSubSplitInput L K)
    (complement : ActionComplement L) (inverse : ActionIsogenyInverse L)
    (lower : ∀ (B : AbelianVariety L) (R : B.points), ActionCDLower B R K)
    {d : ℕ} (hd : 0 < d) {result : Prop} (run : ∀
    (classification :
      (∀ (d : A.pointsOver K →+ A.pointsOver K) (u : A.variety ⟶ A.variety),
        (∀ y, (d y).toMul = y.toMul ≫ u) → ∃ n : ℤ, ∀ y, d y = n • y) ∨
      ∃ (θ conjugation : Point ((markedShort g₂ g₃).baseChange K) →+ Point ((markedShort g₂ g₃).baseChange K)) (t d : ℤ), t^2 - 4*d ≠ 0 ∧
        (∀ y, θ (θ y) = t • θ y - d • y) ∧
        (∀ i, conjugation (weierstrassBasePoint (markedShort g₂ g₃) K (points i)) = weierstrassBasePoint (markedShort g₂ g₃) K (points i)) ∧
        (∀ y, conjugation (θ y) = t • conjugation y - θ (conjugation y)) ∧
        ∀ (f : A.pointsOver K →+ A.pointsOver K) (u : A.variety ⟶ A.variety),
          (∀ y, (f y).toMul = y.toMul ≫ u) →
          ∃ a c : ℤ, ∀ y, identify (f y) = a • identify y + c • θ (identify y))
    (sub : ∀ B : AbelianVariety L, letI := ProductBase.baseTopology B K
      ∀ H : AddSubgroup (B.pointsOver K), IsClosed (H : Set (B.pointsOver K)) →
        IsConnected (H : Set (B.pointsOver K)) →
        (∀ σ : K ≃ₐ[L] K, ∀ y ∈ H, σ • y ∈ H) →
        ∃ (C : AbelianVariety L) (i : C.variety ⟶ B.variety) (_ : IsMonHom i),
          IsClosedImmersion i.left ∧ (mapFieldPoints (L:=K) i).range = H)
    (polar : ∀ (B C : AbelianVariety L) (i : C.variety ⟶ B.variety) [IsMonHom i],
        IsClosedImmersion i.left → ∃ (r : B.variety ⟶ C.variety) (_ : IsMonHom r) (n : ℕ),
          0 < n ∧ i ≫ r = C.multiplication (n:ℤ))
    (division : ∀ (B : AbelianVariety L) (R : B.points),
      DenseRange (fun n : ℤ => pointSupport B.variety (n • R).toMul) → CD17 B R K)
    (hdim : 0 < d), result) : result := by
  exact run (rankMilneClassification e he τ g₂ g₃ points hg₂ hg₃ hp image identify compat uniform)
    (actionSubDescent (actionSubReduced (actionSubSplit descent)))
    (actionPolarRetract complement inverse) (fun B R _ => actionCDDivision B R K (lower B R)) hd

#print axioms rankStopActualReferences
end Q484.HeightFull
