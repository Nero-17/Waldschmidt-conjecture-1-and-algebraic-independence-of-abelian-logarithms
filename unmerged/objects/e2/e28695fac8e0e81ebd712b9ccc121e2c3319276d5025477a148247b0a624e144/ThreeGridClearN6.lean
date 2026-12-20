import Q484.MixedSlots.ThreeGridPoleN6
import Q484.MixedSlots.ThreeGridManyRateN6
namespace Q484.ChartPhysical
open Q484.Crystal Filter
open scoped PeriodPair Topology
set_option maxHeartbeats 2200000
theorem threeGridClearN6 {ι : Type} {d : ℕ} (pp : ι → PeriodPair)
    (z w : ι → (Fin d → ℂ) →ₗ[ℂ] ℂ) (i : ι) (x : Fin d → ℂ) :
    ∃ (h : (Fin d → ℂ) → ℂ) (g : (Fin d → ℂ) → Fin 3 → ℂ),
      AnalyticAt ℂ h x ∧ (∀ j, AnalyticAt ℂ (fun y => g y j) x) ∧
      (∀ᶠ y in 𝓝 x, h y ≠ 0 → ∀ j, g y j = threeGridManyVectorN6 pp z w y (i,j) * h y ^ 3) ∧
      (h = (fun _ => 1) ∨ h = (fun y => z i y - z i x)) := by
  have hz : AnalyticAt ℂ (z i) x := (z i).toContinuousLinearMap.analyticAt x
  have hw : AnalyticAt ℂ (w i) x := (w i).toContinuousLinearMap.analyticAt x
  by_cases h : z i x ∈ (pp i).lattice
  · obtain ⟨f,hf,he⟩ := threeGridPoleN6 (pp i) ⟨z i x,h⟩
    change AnalyticAt ℂ f (z i x) at hf
    simp only at he
    let t := fun y => z i y - z i x
    have ht : AnalyticAt ℂ t x := hz.sub analyticAt_const
    have h0 : AnalyticAt ℂ (fun y => f (z i y)) x := hf.comp hz
    have h1 : AnalyticAt ℂ (fun y => deriv f (z i y)) x := hf.deriv.comp hz
    have h2 : AnalyticAt ℂ (fun y => deriv (deriv f) (z i y)) x := hf.deriv.deriv.comp hz
    refine ⟨t,fun y => ![(w i y - f (z i y)) * t y ^ 3 - t y ^ 2,
      t y - deriv f (z i y) * t y ^ 3, -2 - deriv (deriv f) (z i y) * t y ^ 3],
      ht,?_,?_,Or.inr rfl⟩
    · intro j
      fin_cases j
      · exact ((hw.sub h0).mul (ht.pow 3)).sub (ht.pow 2)
      · exact ht.sub (h1.mul (ht.pow 3))
      · exact analyticAt_const.sub (h2.mul (ht.pow 3))
    · filter_upwards [hz.continuousAt.eventually he] with y hy
      intro hn j
      obtain ⟨e0,e1,e2⟩ := hy (sub_ne_zero.mp hn)
      change z i y - z i x ≠ 0 at hn
      fin_cases j <;> simp [threeGridManyVectorN6,t,e0,e1,e2] <;> field_simp <;> ring
  · refine ⟨fun _ => 1,fun y j => threeGridManyVectorN6 pp z w y (i,j),
      analyticAt_const,?_,Eventually.of_forall (by intros; simp),Or.inl rfl⟩
    intro j
    exact threeGridManyVectorN6Analytic (fun _ : Unit => pp i) (fun _ => z i) (fun _ => w i)
      x (fun _ => h) ((),j)
#print axioms threeGridClearN6
end Q484.ChartPhysical

