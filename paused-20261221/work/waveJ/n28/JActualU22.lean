import AbelThreshold
import GraphSection

namespace Q484.Curve
variable {A X V K : Type*} [AddCommGroup A] [AddCommGroup V]
  [Field K] [Module K V] [CharZero K]

theorem abel_curve_quotient_mk
    (Γ H : AddSubgroup A) [Nontrivial (A ⧸ H)]
    (f : X → A) (L : A →+ V)
    (hH : (H : Set A) ⊆ logPreimage Γ L K)
    (o : X) {g : ℕ}
    (abel : Function.Surjective (fun D : Fin g → X => ∑ i, (f (D i) - f o)))
    (curve : (∀ x, QuotientAddGroup.mk' H (f x) = QuotientAddGroup.mk' H (f o)) ∨
      Function.Surjective ((QuotientAddGroup.mk' H) ∘ f))
    (torsion : {y : A ⧸ H | ∃ n : ℕ, 0 < n ∧ n • y = 0}.Infinite) :
    Function.Surjective ((QuotientAddGroup.mk' H) ∘ f) ∧
      (commonZeros Γ f L K).Infinite := by
  refine abel_curve_quotient Γ f (QuotientAddGroup.mk' H)
    (QuotientAddGroup.mk'_surjective H) L ?_ o abel curve torsion
  intro a ha
  apply hH
  have h : a ∈ (QuotientAddGroup.mk' H).ker := ha
  rwa [QuotientAddGroup.ker_mk'] at h

theorem closure_preimage_subset_commonZeros [TopologicalSpace A] [TopologicalSpace V]
    (Γ : AddSubgroup A) (f : X → A) (L : A →+ V) (hL : Continuous L)
    (hclosed : IsClosed (Submodule.span K (L '' (Γ : Set A)) : Set V)) :
    f ⁻¹' closure (Γ : Set A) ⊆ commonZeros Γ f L K := by
  rw [commonZeros_eq]
  intro x hx
  exact log_mem_of_local_closure hL hclosed
    (fun a ha => Submodule.subset_span (Set.mem_image_of_mem L ha))
    (show f x ∈ closure (Γ : Set A) from hx)

end Q484.Curve
