import Q484.Crystal.TraceSpecialFiber
namespace Q484.Crystal
open IsLocalRing
theorem actual29_common_residue {A B α : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (f : A →+* B) [IsLocalHom f]
    (W : α → WeierstrassCurve A) (T : WeierstrassCurve A)
    (h₁ : ∀ i, (W i).a₁ - T.a₁ ∈ maximalIdeal A)
    (h₂ : ∀ i, (W i).a₂ - T.a₂ ∈ maximalIdeal A)
    (h₃ : ∀ i, (W i).a₃ - T.a₃ ∈ maximalIdeal A)
    (h₄ : ∀ i, (W i).a₄ - T.a₄ ∈ maximalIdeal A)
    (h₆ : ∀ i, (W i).a₆ - T.a₆ ∈ maximalIdeal A) :
    (∀ i, ((W i).map f).map (residue B) = (T.map f).map (residue B)) ∧
    (∀ i j, ((W i).map f).map (residue B) = ((W j).map f).map (residue B)) := by
  have heq (a b : A) (hab : a - b ∈ maximalIdeal A) : residue A a = residue A b := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hab
  have common (i : α) : ((W i).map f).map (residue B) = (T.map f).map (residue B) := by
    apply trace_curve_residue_map f (W i) T
    rw [WeierstrassCurve.ext_iff]
    exact ⟨heq _ _ (h₁ i),heq _ _ (h₂ i),heq _ _ (h₃ i),heq _ _ (h₄ i),heq _ _ (h₆ i)⟩
  exact ⟨common, fun i j => (common i).trans (common j).symm⟩
end Q484.Crystal
