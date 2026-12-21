import JPackSevenTorusCoeff
import JPackSevenPeriodicLift
open Topology
namespace Q484.PackSeven

theorem torusPoint_quotient (d : ℕ) :
    IsQuotientMap (torusPoint (d := d)) := by
  have hc : Continuous (torusPoint (d := d)) := by
    apply continuous_pi
    intro i
    exact (show Continuous (fun x : ℝ => (x : AddCircle (1 : ℝ))) by
      fun_prop).comp (continuous_apply i)
  have hs : Function.Surjective (torusPoint (d := d)) := by
    intro y
    have h : ∀ i, ∃ x : ℝ, (x : AddCircle (1 : ℝ)) = y i :=
      fun i => QuotientAddGroup.mk_surjective (y i)
    choose x hx using h
    exact ⟨x, funext hx⟩
  have ho : IsOpenMap (torusPoint (d := d)) := by
    change IsOpenMap (Pi.map (fun _ : Fin d => fun x : ℝ => (x : AddCircle (1 : ℝ))))
    have hcoord : IsOpenMap (fun x : ℝ => (x : AddCircle (1 : ℝ))) := by
      first
      | exact QuotientAddGroup.isOpenMap_coe (AddSubgroup.zmultiples (1 : ℝ))
      | exact QuotientAddGroup.isOpenMap_coe
    have hsurj : Function.Surjective (fun x : ℝ => (x : AddCircle (1 : ℝ))) :=
      fun y => QuotientAddGroup.mk_surjective y
    apply IsOpenMap.piMap
    all_goals first | exact fun _ : Fin d => hcoord
                    | exact Filter.Eventually.of_forall (fun _ : Fin d => hsurj)
  exact ho.isQuotientMap hc hs

theorem torusPoint_translate {d : ℕ} (x y : Fin d → ℝ)
    (h : torusPoint x = torusPoint y) :
    ∃ m : Fin d → ℤ, y = fun i => x i + (m i : ℝ) := by
  have hi : ∀ i, ∃ n : ℤ, y i = x i + (n : ℝ) := by
    intro i
    have he : (x i : AddCircle (1 : ℝ)) = (y i : AddCircle (1 : ℝ)) := congrFun h i
    have hz : -x i + y i ∈ AddSubgroup.zmultiples (1 : ℝ) := QuotientAddGroup.eq.mp he
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    refine ⟨n, ?_⟩
    rw [zsmul_eq_mul, mul_one] at hn
    linarith
  choose m hm using hi
  exact ⟨m, funext hm⟩

theorem cube_torus_lift {d : ℕ} (F G : (Fin d → ℝ) → ℂ) (hF : Continuous F) (hG : Continuous G)
    (hp : ∀ i ω, Function.Periodic (coordSlice F i ω * coordSlice G i ω) 1) :
    ∃ f : C(UnitAddTorus (Fin d), ℂ), ∀ x, f (torusPoint x) = F x * G x := by
  classical
  have hq := torusPoint_quotient d
  choose r hr using hq.surjective
  let f := fun z => F (r z) * G (r z)
  have he (x : Fin d → ℝ) : f (torusPoint x) = F x * G x := by
    obtain ⟨m, hm⟩ := torusPoint_translate x (r (torusPoint x)) (hr _).symm
    unfold f
    rw [hm]
    exact cube_periodic_shift F G hp x m
  have hc : Continuous f := by
    apply hq.continuous_iff.mpr
    rw [show f ∘ torusPoint = fun x => F x * G x from funext he]
    exact hF.mul hG
  exact ⟨⟨f,hc⟩, he⟩

end Q484.PackSeven
