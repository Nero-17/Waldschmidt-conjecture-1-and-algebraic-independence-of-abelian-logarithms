import Mathlib
namespace Q484.Projection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma cons_span {n : ℕ} {L : Submodule ℤ E} {x : E} {v w : Fin n → E}
    {p : E →ₗ[ℝ] E} (hx : x ∈ L) (hne : x ≠ 0) (hp : p x = 0)
    (hk : ∀ y ∈ L, p y = 0 → ∃ k : ℤ, k • x = y) (hw : ∀ i, w i ∈ L)
    (he : ∀ i, p (w i) = v i) (hi : LinearIndependent ℝ v)
    (hs : Submodule.span ℤ (Set.range v) = L.map (p.restrictScalars ℤ)) :
    LinearIndependent ℝ (Fin.cons x w) ∧ Submodule.span ℤ (Set.range (Fin.cons x w)) = L := by
  constructor
  · apply Fintype.linearIndependent_iff.mpr
    intro c h
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.cons_zero, Fin.cons_succ] at h
    have e := congrArg p h
    simp only [map_add, map_smul, map_sum, hp, smul_zero, zero_add, he, map_zero] at e
    have hc := Fintype.linearIndependent_iff.mp hi (fun i => c i.succ) e
    simp only [hc, zero_smul, Finset.sum_const_zero, add_zero] at h
    exact Fin.cases ((smul_eq_zero.mp h).resolve_right hne) hc
  · let M := Submodule.span ℤ (Set.range (Fin.cons x w))
    have hM : M ≤ L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero => simpa using hx
      | succ j => simpa using hw j
    have hmap : Submodule.span ℤ (Set.range v) ≤ M.map (p.restrictScalars ℤ) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨w i, Submodule.subset_span ⟨i.succ, by simp⟩, he i⟩
    refine le_antisymm hM ?_
    intro y hy
    rw [hs] at hmap
    obtain ⟨z,hz,heq⟩ := hmap (Submodule.mem_map_of_mem hy)
    change p z = p y at heq
    obtain ⟨k,hk'⟩ := hk (y-z) (L.sub_mem hy (hM hz)) (by rw [map_sub, heq, sub_self])
    have hxm : x ∈ M := Submodule.subset_span ⟨0, by simp⟩
    have hsub := M.smul_mem k hxm
    rw [hk'] at hsub
    simpa only [sub_add_cancel] using M.add_mem hsub hz

#print axioms cons_span
end Q484.Projection
