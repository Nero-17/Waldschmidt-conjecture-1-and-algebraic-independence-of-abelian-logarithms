import Q484.HeightFull.MarkedUnitParameterTransition
namespace Q484.Height.MarkedUnit
open Filter Topology
open scoped Classical
variable {G A : Type} [AddCommGroup G] [AddCommGroup A]
theorem threeTransitions (S P : ℂ → ℂ) (q : ℂ) (u : ℂ →+ A)
    (zeros : ∀ z, S z = 0 ↔ u z = 0) (hq : S q ≠ 0)
    (i : Additive ℂˣ →+ G) (s t w : A → G) :
    let r := fun x z => if u x = 0 then t (u z) else
      if u x = -u q then w (u z) else s (u z)
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ l : ℂˣ, s (u z) = t (u z) + i (Additive.ofMul l) ∧
      (l : ℂ) = P z) →
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ l : ℂˣ, s (u z - u q) = w (u z - u q) + i (Additive.ofMul l) ∧
      (l : ℂ) * P z = 1) →
    (∀ z x, u x = 0 → S (z+x) ≠ 0 → P (z+x) = P z) →
    ∀ x, ∀ᶠ z in 𝓝 x, S z ≠ 0 → S (z+q) ≠ 0 →
      ∃ l : ℂˣ, s (u z) = r x z + i (Additive.ofMul l) ∧
        (l : ℂ) * divisorParameter S P (x+q) (z+q) = divisorParameter S P x z := by
  intro r origin pole per x

  have sub : Tendsto (fun z => z-x) (𝓝 x) (𝓝 0) := by
    simpa using! (continuousAt_id (x := x)).sub (continuousAt_const (y := x)) |>.tendsto
  by_cases h : u x = 0
  · have k : S (x+q) ≠ 0 := by rw [ne_eq,zeros,map_add,h,zero_add,← zeros]; exact hq
    filter_upwards [sub.eventually (eventually_nhdsWithin_iff.mp origin)] with z hz nz _
    obtain ⟨l,hl,el⟩ := hz (show z-x ≠ 0 from sub_ne_zero.mpr (by
      intro he; exact nz ((zeros z).mpr (he ▸ h))))
    rw [map_sub,h,sub_zero] at hl
    refine ⟨l,by simpa only [r,if_pos h] using hl,?_⟩
    rw [divisorParameter,if_neg k,divisorParameter,if_pos ((zeros x).mpr h),mul_one,el]
    exact (per (z-x) x h (by simpa using nz)).symm.trans (congrArg P (sub_add_cancel _ _))
  by_cases k : u x = -u q
  · have hx : u (x+q) = 0 := by rw [map_add,k,neg_add_cancel]
    filter_upwards [sub.eventually (eventually_nhdsWithin_iff.mp pole)] with z hz _ nz
    obtain ⟨l,hl,el⟩ := hz (show z-x ≠ 0 from sub_ne_zero.mpr (by
      intro he; subst z; exact nz ((zeros _).mpr hx)))
    rw [map_sub,k,sub_neg_eq_add,add_sub_cancel_right] at hl
    refine ⟨l,by simpa only [r,if_neg h,if_pos k] using hl,?_⟩
    rw [divisorParameter,if_pos ((zeros _).mpr hx),divisorParameter,if_neg (mt (zeros x).mp h)]
    have e := per (z-x) (x+q) hx (by simpa only [← add_assoc,sub_add_cancel] using nz)
    rw [← add_assoc,sub_add_cancel] at e
    rw [e,el]
  · have hx : S (x+q) ≠ 0 := by rw [ne_eq,zeros,map_add,add_eq_zero_iff_eq_neg]; exact k
    filter_upwards with z _ _
    exact ⟨1,by simp [r,h,k],by simp [divisorParameter,hx,mt (zeros x).mp h]⟩
#print axioms threeTransitions
end Q484.Height.MarkedUnit


