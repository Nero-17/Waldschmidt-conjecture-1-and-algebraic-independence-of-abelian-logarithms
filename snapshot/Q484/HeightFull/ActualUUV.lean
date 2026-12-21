import Q484.HeightFull.ActualPolarLawSum

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.AddGraph Q484.Main
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem actualUUVValue {R : Type*} [CommRing R] (x y s w d q m r : R)
    (hw : w = s ^ 2 * d) (hq : (1 - x * s * d) * q = 1)
    (hm : m * (s - x * w) = 1 - y * w) (hr : s * r = 1) :
    (y * s * d - x * d) * q = -m + r := by
  have h : s * ((1 - x * s * d) * (-m + r) - (y * s * d - x * d)) = 0 := by
    linear_combination -hm + (1 - x * s * d) * hr + (y - m * x) * hw
  have e : (1 - x * s * d) * (-m + r) = y * s * d - x * d := by
    linear_combination r * h - ((1 - x * s * d) * (-m + r) - (y * s * d - x * d)) * hr
  rw [← e, mul_comm _ (-m + r), mul_assoc, hq, mul_one]

theorem actualUUV {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (a b : K)
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b))
    {T : Scheme.{0}} (h : T ⟶ (vectorOpen C (actionPolarOpen e b)).left)
    (x y : Γ(T,⊤)) :
    let s := h.appTop (actionPolarParam e b)
    let w := h.appTop ((vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2))
    ∃ D : Γ(T,⊤), (∀ {R : Type} [CommRing R] (φ : Γ(T,⊤) →+* R), φ s = 0 → φ D = 1) ∧
      ∀ {L : Scheme.{0}} (p : L ⟶ T), IsUnit (p.appTop D) →
        ∃ z : Γ(L,⊤), ∀ {R : Type} [CommRing R] (φ : Γ(L,⊤) →+* R) (m r : R),
          m * (φ (p.appTop s) - φ (p.appTop x) * φ (p.appTop w)) =
            1 - φ (p.appTop y) * φ (p.appTop w) →
          φ (p.appTop s) * r = 1 → φ z = -m + r := by
  intro s w
  obtain ⟨d,hw,_⟩ := actualPolarLawChart e a b he image
  have eq : w = s ^ 2 * h.appTop d := by
    dsimp only [w,s]
    rw [hw,map_mul,map_pow]
  refine ⟨1 - x * s * h.appTop d, ?_, ?_⟩
  · intro R inst φ hs
    simp [hs]
  intro L p hu
  obtain ⟨q,hq⟩ := hu.exists_right_inv
  refine ⟨p.appTop (y * s * h.appTop d - x * h.appTop d) * q, ?_⟩
  intro R inst φ m r hm hr
  have hw' := congrArg φ (congrArg p.appTop eq)
  have hq' := congrArg φ hq
  simp only [map_mul,map_pow,map_sub,map_one] at hw' hq' ⊢
  exact actualUUVValue _ _ _ _ _ _ m r hw' hq' hm hr

#print axioms actualUUV
end Q484.HeightFull
