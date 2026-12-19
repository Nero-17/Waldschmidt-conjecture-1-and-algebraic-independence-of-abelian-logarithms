import Q484.CrystalFull.Deuring72Torsor
import Q484.Crystal.TraceIdempotentLift

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
open scoped TensorProduct
universe u

theorem deuring72_branch_lift
    {B R S : Type u} [CommRing B] [IsLocalRing B] [CommRing R] [CommRing S]
    [Algebra B R] [Algebra B S] [Module.Finite B R]
    {ι : Type*} (b : Module.Basis ι B R) (i : ι)
    (e : S) (he : IsIdempotentElem e)
    (diff : S →ₐ[B] R ⊗[B] R)
    (hs : Ideal.Quotient.mk ((maximalIdeal B).map (algebraMap B (R ⊗[B] R))) (diff e) = 1)
    (x : R)
    (inv : ∀ h : (S ⧸ Ideal.span ({1-e} : Set S)) →ₐ[B] R ⊗[B] R,
      h.comp (Ideal.Quotient.mkₐ B (Ideal.span ({1-e} : Set S))) = diff →
      x ⊗ₜ[B] (1 : R) = (1 : R) ⊗ₜ[B] x) :
    ∃! c : B, algebraMap B R c = x := by
  have hd : IsIdempotentElem (diff e) := by
    change diff e * diff e = diff e
    rw [← map_mul, he.eq]
  have h1 : diff e = 1 :=
    trace_idempotent_unique_finite B hd (show IsIdempotentElem (1 : R ⊗[B] R) by
      change (1 : R ⊗[B] R) * 1 = 1
      rw [mul_one]) (by rw [hs,map_one])
  obtain ⟨h,hh,_⟩ := (trace_branch_factor B e diff).mp h1
  exact deuring72_branch_scalar b i x (inv h hh)

#print axioms deuring72_branch_lift
end Q484.CrystalFull
