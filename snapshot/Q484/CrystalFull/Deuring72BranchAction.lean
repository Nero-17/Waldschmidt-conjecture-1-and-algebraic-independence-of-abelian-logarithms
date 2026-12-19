import Q484.CrystalFull.Deuring72BranchLift

namespace Q484.CrystalFull
open IsLocalRing
open scoped TensorProduct
universe u

theorem deuring72_branch_action
    {B R S : Type u} [CommRing B] [IsLocalRing B] [CommRing R] [CommRing S]
    [Algebra B R] [Algebra B S] [Module.Finite B R]
    {ι : Type*} (b : Module.Basis ι B R) (i : ι)
    (e : S) (he : IsIdempotentElem e)
    (diff : S →ₐ[B] R ⊗[B] R)
    (hs : Ideal.Quotient.mk ((maximalIdeal B).map (algebraMap B (R ⊗[B] R))) (diff e) = 1)
    (act : R →ₐ[B] R ⊗[B] (S ⧸ Ideal.span ({1-e} : Set S)))
    (law : ∀ h : (S ⧸ Ideal.span ({1-e} : Set S)) →ₐ[B] R ⊗[B] R,
      h.comp (Ideal.Quotient.mkₐ B (Ideal.span ({1-e} : Set S))) = diff →
      ∀ y : R, Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft :
        R →ₐ[B] R ⊗[B] R) h (fun _ _ => mul_comm _ _) (act y) = (1 : R) ⊗ₜ[B] y)
    (x : R) :
    act x = x ⊗ₜ[B] (1 : S ⧸ Ideal.span ({1-e} : Set S)) ↔
    ∃! c : B, algebraMap B R c = x := by
  constructor
  · intro inv
    apply deuring72_branch_lift b i e he diff hs x
    intro h hh
    have eq := law h hh x
    rw [inv] at eq
    change (x ⊗ₜ[B] (1 : R)) * h 1 = (1 : R) ⊗ₜ[B] x at eq
    rw [map_one, mul_one] at eq
    exact eq
  · rintro ⟨c,hc,_⟩
    rw [← hc, act.commutes]
    exact (Algebra.TensorProduct.includeLeft :
      R →ₐ[B] R ⊗[B] (S ⧸ Ideal.span ({1-e} : Set S))).commutes c |>.symm

#print axioms deuring72_branch_action
end Q484.CrystalFull
