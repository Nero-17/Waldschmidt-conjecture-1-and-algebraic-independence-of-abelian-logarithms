import Q484.CrystalFull.LiftRational
import Q484.Crystal.GraphShrink
import Q484.Crystal.PlaneVanish
import Q484.Crystal.ClearedVanish
import Q484.Crystal.GraphRegularCharts

namespace Q484.CrystalFull
open Q484.Crystal Filter MvPolynomial

/- A rational nonscalar point-group endomorphism has a regular formula on
a principal open. Its translate covers every remaining point, with the
same point-group endomorphism on the overlap. -/
set_option maxHeartbeats 1500000 in
theorem deuring72_cm_trigger {k : Type*} [Field k] [IsAlgClosed k] [Infinite k]
    [DecidableEq k] (E : WeierstrassCurve k) [E.IsElliptic]
    (a : AddMonoid.End E.toAffine.Point) (rat : TraceRationalMap a)
    (ns : ∀ m : ℤ, a ≠ (m : AddMonoid.End E.toAffine.Point)) :
    ∃ P Q : Bool → MvPolynomial Bool k,
      let D := {x | x ∈ affineOpen E.toAffine ∧ ∀ i, eval (affineCoords E.toAffine x) (Q i) ≠ 0}
      let S := Localization.Away (planeProjection E (Q false * Q true))
      let f := (algebraMap (planeCoordinateRing E) S).comp (planeProjection E)
      Dᶜ.Finite ∧ ∃ g : planeCoordinateRing E →+* S,
        (∀ r : k, g (planeProjection E (C r)) = f (C r)) ∧
        (∀ i, g (planeProjection E (X i)) * f (Q i) = f (P i)) ∧
        (∀ x ∈ D, ∃ h : onGraph E.toAffine P Q x (a x), ∃ v : S →+* k,
          v.comp (algebraMap (planeCoordinateRing E) S) = graph_point_eval E x h.1 ∧
          v.comp g = graph_point_eval E (a x) h.2.2.1) ∧
        ∃ t ∈ D, ∀ x, (x ∈ D ∨ x+t ∈ D) ∧ a x = a (x+t) - a t := by
  have nz : a ≠ 0 := by simpa only [Int.cast_zero] using ns 0
  obtain ⟨T,hT⟩ := graph_of_nonzero_rational E a rat nz
  obtain ⟨P,Q,hn,hf⟩ := graph_shrink E.toAffine (fun i => T (false,i)) (fun i => T (true,i)) a hT
  have eq := plane_dvd_cofinite E _ (planeCleared_cofinite E P Q hn
    (Eventually.of_forall fun z hz hu => ⟨a z,hf z hz hu⟩))
  refine ⟨P,Q,?_⟩
  intro D S f
  haveI : Infinite E.toAffine.Point := infinite_affine_points _
  have ev (i : Bool) : ∀ᶠ z in cofinite, z ∈ affineOpen E.toAffine ∧
      eval (affineCoords E.toAffine z) (Q i) ≠ 0 := by
    obtain ⟨z,hz,hne⟩ := hn i
    exact affine_polynomial_cofinite E.toAffine _ z hz hne
  have hD : Dᶜ.Finite := by
    change ∀ᶠ x in cofinite, x ∈ D
    filter_upwards [ev false,ev true] with x h₀ h₁
    exact ⟨h₀.1,fun i => by cases i; exact h₀.2; exact h₁.2⟩
  obtain ⟨g,hg,hxy⟩ := graphRegularAway (S := S) E E P Q eq
  obtain ⟨t,ht,hc,_⟩ := two_chart_extension D hD a a (fun _ _ => rfl)
  refine ⟨hD,g,hg,hxy,?_,t,ht,fun x => ⟨hc x,?_⟩⟩
  · intro x hx
    have h := hf x hx.1 hx.2
    exact ⟨h,graph_evaluation E P Q g hg hxy x (a x) h⟩
  · rw [map_add,add_sub_cancel_right]

end Q484.CrystalFull

