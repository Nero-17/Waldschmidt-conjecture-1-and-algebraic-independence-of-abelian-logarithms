import Mathlib

namespace Q484.OneEquation
open Submodule

theorem n15_lift_basis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (Φ : E →L[ℝ] ℝ)
    (K : Submodule ℤ (LinearMap.ker Φ.toLinearMap))
    (sat : ∀ x : LinearMap.ker Φ.toLinearMap, x ∈ K ↔ (x : E) ∈ L)
    {n : ℕ} (w : Fin n → LinearMap.ker Φ.toLinearMap)
    (hw : LinearIndependent ℝ w) (hk : span ℤ (Set.range w) = K)
    (g : ℕ) (hg : 0 < g) (v₀ : E) (hv₀ : v₀ ∈ L) (lift : Φ v₀ = (g : ℝ))
    (decomp : ∀ x ∈ L, ∃ y ∈ L, Φ y = 0 ∧ ∃ k : ℤ, x = y + k • v₀) :
    ∃ v : Fin (n+1) → E, (∀ i : Fin n, v i.castSucc = (w i : E)) ∧
      v (Fin.last n) = v₀ ∧ LinearIndependent ℝ v ∧ span ℤ (Set.range v) = L := by
  let v : Fin (n+1) → E := Fin.snoc (fun i => (w i : E)) v₀
  have init (i : Fin n) : v i.castSucc = (w i : E) := by simp [v]
  have last : v (Fin.last n) = v₀ := by simp [v]
  refine ⟨v, init, last, ?_, le_antisymm ?_ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_castSucc, last] at hc
    simp only [init] at hc
    have hzero (i : Fin n) : Φ (w i : E) = 0 := (w i).property
    have hφ := congrArg Φ hc
    simp only [map_add, map_sum, map_smul, hzero, mul_zero, Finset.sum_const_zero,
      zero_add, lift, smul_eq_mul, map_zero] at hφ
    have hlast := (mul_eq_zero.mp hφ).resolve_right (by positivity)
    rw [hlast, zero_smul, add_zero] at hc
    have hker : ∑ i : Fin n, c i.castSucc • w i = 0 := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero] using hc
    intro j
    by_cases hj : j = Fin.last n
    · exact hj.symm ▸ hlast
    obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last hj
    exact Fintype.linearIndependent_iff.mp hw (fun t => c t.castSucc) hker i
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj : j = Fin.last n
    · rw [hj,last]
      exact hv₀
    obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last hj
    rw [init]
    apply (sat (w i)).mp
    rw [← hk]
    exact subset_span (Set.mem_range_self i)
  · have hsub : K ≤ (span ℤ (Set.range v)).comap
        ((LinearMap.ker Φ.toLinearMap).subtype.restrictScalars ℤ) := by
      rw [← hk]
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      change (w i : E) ∈ span ℤ (Set.range v)
      exact subset_span ⟨i.castSucc,init i⟩
    intro x hx
    obtain ⟨y,hy,hy₀,k,rfl⟩ := decomp x hx
    have hyK := (sat ⟨y,hy₀⟩).mpr hy
    exact add_mem (hsub hyK) ((span ℤ (Set.range v)).smul_mem k
      (subset_span ⟨Fin.last n,last⟩))

end Q484.OneEquation
