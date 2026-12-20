import Q484.HeightFull.ActualPolarLawChart

namespace Q484.HeightFull

/-- At an output R near O, the third intersection with the line is -R.
Its Y-chart coordinates are (-s,-w), so the outgoing correction is +1/s. -/
theorem actualPolarLawSum {R : Type*} [CommRing R]
    (s w d x y : R) (hw : w = s ^ 2 * d)
    (hd : ∃ t : R, d = s * t) (hu : IsUnit (1 - x * s * d)) :
    ∃ z : R, (∃ t : R, z = s * t) ∧
      ∀ m r : R, m * (s - x * w) = 1 - y * w → s * r = 1 → -m + r = z := by
  obtain ⟨z,hz,law⟩ := actualPolarLawRegular s w d x (-y) hw hd hu
  obtain ⟨t,ht⟩ := hz
  refine ⟨-z, ⟨-t, by rw [mul_neg,ht]⟩, ?_⟩
  intro m r hm hr
  have h := law (-m) r (by rw [neg_mul,hm,neg_mul]; ring) hr
  rw [← h]
  ring

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.AddGraph Q484.Main
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- The same principal open works for the incoming and outgoing chart.
Pullback may be to a nonreduced test, and the other point can vary freely. -/
theorem actualPolarLawTest {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (a b : K)
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b)) :
    ∃ d : Γ((vectorOpen C (actionPolarOpen e b)).left, ⊤),
    ∀ {T : Scheme.{0}} (p : T ⟶ (vectorOpen C (actionPolarOpen e b)).left)
      (x y : Γ(T, ⊤)),
    let s := p.appTop (actionPolarParam e b)
    let w := p.appTop ((vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2))
    (s = 0 → IsUnit (1 - x * s * p.appTop d)) ∧
    (IsUnit (1 - x * s * p.appTop d) →
      ∃ z u : Γ(T, ⊤), (∃ t, z = s * t) ∧ (∃ t, u = s * t) ∧
        ∀ m r : Γ(T, ⊤), s * r = 1 →
          (m * (s - x * w) = -1 - y * w → -m - r = z) ∧
          (m * (s - x * w) = 1 - y * w → -m + r = u)) := by
  obtain ⟨d,hw,t,hd⟩ := actualPolarLawChart e a b he image
  refine ⟨d, ?_⟩
  intro T p x y s w
  constructor
  · intro hs
    simp [hs]
  intro hu
  have hw' : w = s ^ 2 * p.appTop d := by
    dsimp only [w,s]
    rw [hw,map_mul,map_pow]
  have hd' : ∃ v, p.appTop d = s * v := by
    exact ⟨p.appTop t, by rw [hd,map_mul]⟩
  obtain ⟨z,hz,h⟩ := actualPolarLawRegular s w _ x y hw' hd' hu
  obtain ⟨u,hu',g⟩ := actualPolarLawSum s w _ x y hw' hd' hu
  exact ⟨z,u,hz,hu',fun m r hr => ⟨fun hm => h m r hm hr,fun hm => g m r hm hr⟩⟩

#print axioms actualPolarLawSum
#print axioms actualPolarLawTest
end Q484.HeightFull

