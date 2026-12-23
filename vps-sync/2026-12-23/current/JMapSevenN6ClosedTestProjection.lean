import Mathlib

namespace Q484.Projection
open scoped InnerProductSpace

/-- Only the component in K enters the adjoint test. The discarded component
annihilates both the second projection of the graph and the candidate datum. -/
theorem n6ClosedTestProjection {U H : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : Submodule ℝ (WithLp 2 (U × H))) (hS : IsClosed (S : Set (WithLp 2 (U × H))))
    (K : Submodule ℝ H) (hK : IsClosed (K : Set H))
    (rangeK : ∀ p : WithLp 2 (U × H), p ∈ S → p.snd ∈ K)
    (u : U) (f : H) (hf : f ∈ K)
    (test : ∀ y ∈ K, ∀ z : U, (∀ p : WithLp 2 (U × H), p ∈ S → ⟪y, p.snd⟫_ℝ = ⟪z, p.fst⟫_ℝ) →
      ⟪u, z⟫_ℝ = ⟪f, y⟫_ℝ) :
    WithLp.toLp 2 (u,f) ∈ S := by
  haveI : CompleteSpace ↥K := hK.completeSpace_coe
  haveI : CompleteSpace ↥S := hS.completeSpace_coe
  rw [← S.orthogonal_orthogonal]
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro v hv
  obtain ⟨y,hy,w,hw,decomp⟩ := K.exists_add_mem_mem_orthogonal v.snd
  have adj (p : WithLp 2 (U × H)) (hp : p ∈ S) : ⟪y, p.snd⟫_ℝ = ⟪-v.fst, p.fst⟫_ℝ := by
    have eq := (S.mem_orthogonal' v).mp hv p hp
    change ⟪v.fst, p.fst⟫_ℝ + ⟪v.snd, p.snd⟫_ℝ = 0 at eq
    have vanish := (K.mem_orthogonal' w).mp hw p.snd (rangeK p hp)
    rw [decomp,inner_add_left,vanish,add_zero] at eq
    rw [inner_neg_left]
    linarith
  have eq := test y hy (-v.fst) adj
  rw [inner_neg_right] at eq
  change ⟪u, v.fst⟫_ℝ + ⟪f, v.snd⟫_ℝ = 0
  rw [decomp,inner_add_right,(K.mem_orthogonal w).mp hw f hf,add_zero]
  linarith

#print axioms n6ClosedTestProjection
end Q484.Projection
