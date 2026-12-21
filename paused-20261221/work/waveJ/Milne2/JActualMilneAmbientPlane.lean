import JAmbientAppComplex
import Q484.Spectral.N6OfOrdinary
import Q484.Main.LogarithmsRankFromATG25

namespace Q484.Main
open Q484.Spectral Q484.Tensor Q484.Perimeter
open scoped Classical

theorem actualMilneAmbientPlane (T : ImageTarget) (ordinary : T.ordinary)
    (f : ℝ × ℝ → T.Y) (iso : ∀ a b, T.dist (f a) (f b) = cartesianLength a b) :
    atgComplexFlat25 ∧
      (probeEuclideanTarget (ambientPlaneCost1454 T f)).ordinary ∧
      ∀ a b : ℝ × ℝ,
        let V : Set (ℝ × ℝ) := {a,b}
        ambientPlaneCost1454 T f V (fun x : V => x.val)
          (fun i => i ∈ (Set.univ : Set V) → ZMod 2)
          (fullDiagonal Set.univ (ZMod 2)) = cartesianLength a b := by
  have h := ordinaryAmbientPlane1454 T ordinary f iso
  exact ⟨⟨T,(n6OfOrdinary ordinary).full,f,iso⟩,h,
    actualTwoPoint1444 (ambientPlaneCost1454 T f) h⟩

end Q484.Main
