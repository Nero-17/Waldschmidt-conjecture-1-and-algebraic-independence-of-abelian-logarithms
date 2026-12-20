import Q484.Crystal.LocalAreaP23
import Q484.Crystal.LocalVectorBase23
import Q484.Crystal.LocalVector23

namespace Q484.Crystal.NeroFirstCopy
open MulOpposite

theorem jointSmallP24 {F L K D W H : Type} [Field F] [NormedField L] [NormedField K]
    [Ring D] [AddCommGroup W] [Module L W] [AddCommGroup H] [Module K H]
    (i : F →+* L) (δ : L →+* K) (σ : F →+* K) (hi : DenseRange i)
    (hδ : Continuous δ) (hs : σ = δ.comp i)
    (g : (K × K) ≃ₗ[K] H) (f : Module.Basis (Fin 2) L W)
    (T : W →ₛₗ[δ] H) (ht : ∀ j, T (f j) = cupOrderedBasis23 g j)
    (p : Dᵐᵒᵖ →+* Module.End K H) (ζ J : D)
    (hζ : ∀ u, ∃ v, T v = p (op ζ) (T u))
    (hJ : ∀ u, ∃ v, T v = p (op J) (T u))
    (r : Fin 4) (j a : Fin 2) :
    (cupOrderedBasis23 g).repr
      (p (op (firstQuotientArrow (2*ζ+1) J r)) (cupOrderedBasis23 g j)) a ∈
        fixedUniqueClosure σ := by
  let S : Subring D :=
    { carrier := {d | ∀ u, ∃ v, T v = p (op d) (T u)}
      zero_mem' := by intro u; exact ⟨0, by simp⟩
      one_mem' := by intro u; exact ⟨u, by simp⟩
      add_mem' := by
        intro x y hx hy u
        obtain ⟨v, hv⟩ := hx u
        obtain ⟨w, hw⟩ := hy u
        exact ⟨v+w, by simp only [map_add, hv, hw, op_add, LinearMap.add_apply]⟩
      neg_mem' := by
        intro x hx u
        obtain ⟨v, hv⟩ := hx u
        exact ⟨-v, by simp only [map_neg, hv, op_neg, LinearMap.neg_apply]⟩
      mul_mem' := by
        intro x y hx hy u
        obtain ⟨v, hv⟩ := hx u
        obtain ⟨w, hw⟩ := hy v
        exact ⟨w, by rw [hw, hv, op_mul, map_mul]; rfl⟩ }
  let z : S := ⟨ζ, hζ⟩
  let q : S := ⟨J, hJ⟩
  have h : firstQuotientArrow (2*ζ+1) J r ∈ S := by
    have he : S.subtype (firstQuotientArrow (2*z+1) q r) =
        firstQuotientArrow (2*ζ+1) J r := by
      fin_cases r <;> simp [firstQuotientArrow, z, q] <;> rfl
    rw [← he]
    exact (firstQuotientArrow (2*z+1) q r).property
  change ∀ u, ∃ v, T v = p (op (firstQuotientArrow (2*ζ+1) J r)) (T u) at h
  obtain ⟨v, hv⟩ := h (f j)
  rw [ht] at hv
  exact localVector23 i δ σ hi hδ hs (cupOrderedBasis23 g) _
    (fun b => f.repr v b) (hv.symm.trans (localVectorBase23 δ f _ T ht v)) a

#print axioms jointSmallP24
end Q484.Crystal.NeroFirstCopy

