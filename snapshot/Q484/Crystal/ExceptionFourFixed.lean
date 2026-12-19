import Mathlib

namespace Q484.Crystal

variable {E V : Type} [Field E] [CharZero E] [AddCommGroup V] [Module E V]

/-- In the basis 1,√(-3), averaging eliminates the second coordinate. -/
theorem exceptionFourFixedScalar (bar : E ≃+* E) (α : E) (ha : bar α = -α)
    (basis : ∀ y : E, ∃ a b : ℚ, y = (a : E) + (b : E) * α)
    (y : E) (hy : bar y = y) : ∃ a : ℚ, y = (a : E) := by
  obtain ⟨a,b,h⟩ := basis y
  have h' := congrArg bar h
  rw [hy, map_add, map_mul, map_ratCast, map_ratCast, ha] at h'
  refine ⟨a, ?_⟩
  apply mul_left_cancel₀ (show (2 : E) ≠ 0 by norm_num)
  linear_combination h + h'

/-- The two tagged rows are fixed. The submodule test expresses equality
of the column spans and can be applied separately to every original row. -/
theorem exceptionFourFixedPair (bar : E ≃+* E) (α : E) (ha : bar α = -α)
    (hn : α ≠ 0) (K : V →+ V) (hK : ∀ (c : E) v, K (c • v) = bar c • K v)
    (hKK : ∀ v, K (K v) = v) (u : V) :
    K (u + K u) = u + K u ∧ K (α • (u - K u)) = α • (u - K u) ∧
    ∀ W : Submodule E V, (u ∈ W ∧ K u ∈ W) ↔
      (u + K u ∈ W ∧ α • (u - K u) ∈ W) := by
  refine ⟨by rw [map_add, hKK, add_comm], ?_, ?_⟩
  · rw [hK, ha, map_sub, hKK, neg_smul, ← smul_neg, neg_sub]
  intro W
  constructor
  · rintro ⟨h,g⟩
    exact ⟨W.add_mem h g, W.smul_mem α (W.sub_mem h g)⟩
  rintro ⟨hs,hd⟩
  have hm := W.smul_mem α⁻¹ hd
  rw [inv_smul_smul₀ hn] at hm
  have htwo : (2 : E) ≠ 0 := by norm_num
  have h₁ := W.add_mem hs hm
  have h₂ := W.sub_mem hs hm
  rw [show u + K u + (u - K u) = (2 : E) • u by rw [two_smul]; abel] at h₁
  rw [show u + K u - (u - K u) = (2 : E) • K u by rw [two_smul]; abel] at h₂
  constructor
  · simpa only [inv_smul_smul₀ htwo] using W.smul_mem (2 : E)⁻¹ h₁
  · simpa only [inv_smul_smul₀ htwo] using W.smul_mem (2 : E)⁻¹ h₂

variable {ι β γ : Type} [Fintype ι] [DecidableEq ι]

theorem exceptionFourFixedColumns (P : (ι → E) →ₗ[E] V) (σ : E ≃+* E)
    (T : V →+ V) (hT : ∀ (a : E) v, T (a • v) = σ a • T v)
    (hP : ∀ i, T (P (Pi.single i 1)) = P (Pi.single i 1)) (y : ι → E) :
    T (P y) = P (fun i => σ (y i)) := by
  have expand (z : ι → E) : P z = ∑ i, z i • P (Pi.single i 1) := by
    have hz : (∑ i, z i • (Pi.single i 1 : ι → E)) = z := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    exact (congrArg P hz).symm.trans (by simp only [map_sum, map_smul])
  rw [expand y, expand (fun i => σ (y i)), map_sum]
  simp only [hT, hP]

/-- The image of the kernel of a rational row is stable under every
prescribed conjugation. Minimality then forces this image to be the
whole range. This proof also covers a zero image. -/
theorem exceptionFourFixedMinimal (P : (ι → E) →ₗ[E] V) (r : (ι → E) →ₗ[E] E)
    (x : β → ι → E) (σ : γ → E ≃+* E) (T : γ → V →+ V)
    (hT : ∀ s (a : E) v, T s (a • v) = σ s a • T s v)
    (hP : ∀ s i, T s (P (Pi.single i 1)) = P (Pi.single i 1))
    (hr : ∀ i, ∃ q : ℚ, r (Pi.single i 1) = (q : E))
    (hmin : ∀ W : Submodule E V, (∀ j, P (x j) ∈ W) →
      (∀ s v, v ∈ W → T s v ∈ W) → LinearMap.range P ≤ W)
    (hker : ∀ y, P y = 0 → r y = 0) (hx : ∀ j, r (x j) = 0) : r = 0 := by
  have hsub : LinearMap.range P ≤ (LinearMap.ker r).map P := by
    apply hmin
    · exact fun j => ⟨x j, LinearMap.mem_ker.mpr (hx j), rfl⟩
    rintro s _ ⟨y,hy,rfl⟩
    refine ⟨fun i => σ s (y i), LinearMap.mem_ker.mpr ?_,
      (exceptionFourFixedColumns P (σ s) (T s) (hT s) (hP s) y).symm⟩
    have he : σ s (r y) = r (fun i => σ s (y i)) := by
      apply exceptionFourFixedColumns r (σ s) (σ s).toRingHom.toAddMonoidHom
      · intro a v
        exact map_mul (σ s) a v
      intro i
      obtain ⟨q,hq⟩ := hr i
      change σ s (r (Pi.single i 1)) = _
      rw [hq, map_ratCast]
    rw [← he, LinearMap.mem_ker.mp hy, map_zero]
  apply LinearMap.ext
  intro y
  obtain ⟨z,hz,he⟩ := hsub (show P y ∈ LinearMap.range P from ⟨y,rfl⟩)
  have hd := hker (y-z) (by rw [map_sub, he, sub_self])
  rw [map_sub, LinearMap.mem_ker.mp hz, sub_zero] at hd
  exact hd

#print axioms exceptionFourFixedScalar
#print axioms exceptionFourFixedPair
#print axioms exceptionFourFixedColumns
#print axioms exceptionFourFixedMinimal
end Q484.Crystal
