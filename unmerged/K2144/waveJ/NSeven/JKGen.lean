import Mathlib

open scoped TensorProduct

namespace Q484.Main

theorem jkGen (R S : Type*) {A ι : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] (x : ι → A)
    (hx : Algebra.adjoin R (Set.range x) = ⊤) :
    Algebra.adjoin S (Set.range (fun i => (1 : S) ⊗ₜ[R] x i)) = ⊤ := by
  let B := Algebra.adjoin S (Set.range (fun i => (1 : S) ⊗ₜ[R] x i))
  let f : A →ₐ[R] S ⊗[R] A := Algebra.TensorProduct.includeRight
  have h : Algebra.adjoin R (Set.range x) ≤ (B.restrictScalars R).comap f := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    change (1 : S) ⊗ₜ[R] x i ∈ B
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  rw [hx] at h
  apply top_unique
  intro z hz
  clear hz
  change z ∈ B
  induction z using TensorProduct.induction_on with
  | zero => exact B.zero_mem
  | add _ _ hu hv => exact B.add_mem hu hv
  | tmul s a =>
    have ha : (1 : S) ⊗ₜ[R] a ∈ B := h (show a ∈ (⊤ : Subalgebra R A) from trivial)
    have hs : s ⊗ₜ[R] (1 : A) ∈ B := B.algebraMap_mem s
    simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using B.mul_mem hs ha

#print axioms jkGen

end Q484.Main
