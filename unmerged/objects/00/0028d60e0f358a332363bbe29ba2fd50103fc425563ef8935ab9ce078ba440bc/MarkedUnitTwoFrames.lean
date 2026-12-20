import Q484.HeightFull.MarkedUnitParameterTransition
namespace Q484.Height.MarkedUnit
open Filter Topology
variable {E G : Type} [AddCommGroup E] [AddCommGroup G]
open scoped Classical in
noncomputable def twoFrames (q : E) (b origin pole : E → G) (x z : E) : G :=
  if x = 0 then origin z else if x = -q then pole z else b z

theorem twoFrames_transition (q : ℂ) (u : ℂ →+ E) (hq : u q ≠ 0)
    (S : ℂ → ℂ) (zeros : ∀ z, S z = 0 ↔ u z = 0)
    (i : Additive ℂˣ →+ G) (b origin pole : E → G) (p : E → ℂ)
    (pos : ∀ x, u x = 0 → ∀ᶠ z in 𝓝 x, u z ≠ 0 → u (z+q) ≠ 0 →
      ∃ l : ℂˣ, b (u z) = origin (u z) + i (Additive.ofMul l) ∧ (l : ℂ) = p (u z))
    (neg : ∀ x, u x = -u q → ∀ᶠ z in 𝓝 x, u z ≠ 0 → u (z+q) ≠ 0 →
      ∃ l : ℂˣ, b (u z) = pole (u z) + i (Additive.ofMul l) ∧ (l : ℂ) * p (u (z+q)) = 1) :
    ∀ x, ∀ᶠ z in 𝓝 x, S z ≠ 0 → S (z+q) ≠ 0 →
      ∃ l : ℂˣ, b (u z) = twoFrames (u q) b origin pole (u x) (u z) + i (Additive.ofMul l) ∧
        (l : ℂ) * divisorParameter S (p ∘ u) (x+q) (z+q) = divisorParameter S (p ∘ u) x z := by
  intro x
  have e : S (x+q) = 0 ↔ u x = -u q := by rw [zeros,map_add,add_eq_zero_iff_eq_neg]
  by_cases h : u x = 0
  · have hn : u x ≠ -u q := by simpa [h] using hq
    filter_upwards [pos x h] with z hz a c
    obtain ⟨l,hl,ll⟩ := hz (mt (zeros z).mpr a) (mt (zeros _).mpr c)
    exact ⟨l,by simpa [twoFrames,h] using hl,by rw [divisorParameter,if_neg (mt e.mp hn),divisorParameter,if_pos ((zeros x).mpr h),mul_one]; exact ll⟩
  by_cases hn : u x = -u q
  · filter_upwards [neg x hn] with z hz a c
    obtain ⟨l,hl,ll⟩ := hz (mt (zeros z).mpr a) (mt (zeros _).mpr c)
    exact ⟨l,by simpa [twoFrames,h,hn,hq] using hl,by rw [divisorParameter,if_pos (e.mpr hn),divisorParameter,if_neg (mt (zeros x).mp h)]; exact ll⟩
  filter_upwards with z _ _
  exact ⟨1,by simp [twoFrames,h,hn],by rw [divisorParameter,if_neg (mt e.mp hn),divisorParameter,if_neg (mt (zeros x).mp h)]; simp⟩

#print axioms twoFrames_transition
end Q484.Height.MarkedUnit

