import Mathlib

namespace Q484.Crystal
open IsLocalRing Polynomial
variable {R : Type*} [CommRing R]

set_option maxHeartbeats 800000 in
open AdicCompletion in
private theorem transport_complete_fin {B : Type*} [CommRing B] (I : Ideal B)
    [IsAdicComplete I B] (n : ℕ) : IsAdicComplete I (Fin n → B) := by
  apply of_bijective_iff.mp
  have h (v : Fin n → B) (i : Fin n) :
      piEquivFin I n (of I _ v) i = of I B (v i) := by
    simp only [piEquivFin_apply, AdicCompletion.pi, LinearMap.pi_apply,
      AdicCompletion.map_of, LinearMap.proj_apply]
  constructor
  · intro x y e
    funext i
    apply of_injective I B
    rw [← h, ← h, e]
  · intro y
    choose x hx using fun i => of_surjective I B (piEquivFin I n y i)
    refine ⟨x,(piEquivFin I n).injective ?_⟩
    funext i
    exact (h x i).trans (hx i)

open AdicCompletion in
private theorem transport_precomplete_finite (B : Type*) [CommRing B] (I : Ideal B)
    [IsAdicComplete I B] [Algebra B R] [Module.Finite B R] : IsPrecomplete I R := by
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' B R
  haveI := transport_complete_fin I n
  apply of_surjective_iff.mp
  intro y
  obtain ⟨v,rfl⟩ := map_surjective_of_mkQ_comp_surjective (I := I) (f := f)
    ((Submodule.mkQ_surjective _).comp hf) y
  obtain ⟨x,rfl⟩ := of_surjective I _ v
  exact ⟨f x,(map_of I f x).symm⟩

open AdicCompletion in
theorem transport_adic_complete_free (B : Type*) [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] [Algebra B R] [Module.Finite B R]
    [Module.Free B R] : IsAdicComplete ((maximalIdeal B).map (algebraMap B R)) R := by
  let v := (Module.finBasis B R).equivFun
  haveI := transport_complete_fin (maximalIdeal B) (Module.finrank B R)
  haveI : IsHausdorff (maximalIdeal B) R := by
    apply of_injective_iff.mp
    intro x y h
    apply v.injective
    apply of_injective (maximalIdeal B) (Fin (Module.finrank B R) → B)
    have t := congrArg (AdicCompletion.map (maximalIdeal B) v.toLinearMap) h
    rw [map_of,map_of] at t
    exact t
  haveI := transport_precomplete_finite (R := R) B (maximalIdeal B)
  haveI : IsAdicComplete (maximalIdeal B) R := { }
  exact (IsAdicComplete.map_algebraMap_iff _ _).mpr inferInstance

theorem transport_unramified_complete (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S]
    [Algebra ℤ_[p] S] [Module.Finite ℤ_[p] S] [Module.Free ℤ_[p] S] :
    IsAdicComplete (Ideal.span {(p:S)}) S := by
  have h := transport_adic_complete_free (R := S) ℤ_[p]
  rw [PadicInt.maximalIdeal_eq_span_p,Ideal.map_span,Set.image_singleton,map_natCast] at h
  exact h
#print axioms transport_unramified_complete
end Q484.Crystal
