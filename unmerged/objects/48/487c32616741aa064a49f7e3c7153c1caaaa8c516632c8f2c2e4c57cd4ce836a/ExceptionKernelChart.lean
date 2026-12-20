import Q484.CrystalFull.ManyIdeal

namespace Q484.Crystal
open Q484.CrystalFull MvPolynomial

/-- The determinant ideal imposes no relation on the three coordinates of
the transposed standard chart. Test on the open chart over the
coefficient field. -/
theorem exceptionKernelChart (k : Type) [Field k] [CharZero k] {K : Type} [Field K] [Algebra k K]
    {σ : Type} [Fintype σ] [DecidableEq σ] (X : σ → Frame K)
    (kernel : ∀ p : MvPolynomial (Slots σ) k, MvPolynomial.aeval (entries X) p = 0 ↔
      p ∈ Ideal.span (Set.range (manyDet (σ:=σ) k))) :
    AlgebraicIndependent k (chart (fun _ => true) (fun i => (X i).transpose)) := by
  let pick : σ × Fin 3 → Slots σ := fun t =>
    (t.1, ![(0,0),(1,0),(0,1)] t.2)
  have he : entries X ∘ pick = chart (fun _ => true) (fun i => (X i).transpose) := by
    funext ⟨i,j⟩
    fin_cases j <;> rfl
  apply algebraicIndependent_iff.mpr
  intro p hp
  have hm := (kernel (rename pick p)).mp (by rw [aeval_rename, he, hp])
  apply MvPolynomial.map_injective (algebraMap k k) (algebraMap k k).injective
  rw [map_zero]
  let S : σ × Fin 3 → Set k := fun _ => {a | a ≠ 0}
  apply MvPolynomial.funext_set S (fun _ => (Set.finite_singleton (0 : k)).infinite_compl)
  intro x hx
  let T : σ → Frame k := fun i =>
    !![x (i,0),x (i,2);x (i,1),(1+x (i,2)*x (i,1))/x (i,0)]
  have ht (i : σ) : (T i).det = 1 := by
    have ha : x (i,0) ≠ 0 := hx _ (Set.mem_univ _)
    simp [T, Matrix.det_fin_two, mul_div_cancel₀ _ ha]
  have incl : Ideal.span (Set.range (manyDet (σ:=σ) k)) ≤
      RingHom.ker (aeval (entries T) : MvPolynomial (Slots σ) k →ₐ[k] k) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change aeval (entries T) (manyDet k i) = 0
    have h := ht i
    rw [Matrix.det_fin_two] at h
    simp [manyDet, entries, h]
  have hz : aeval (entries T) (rename pick p) = 0 := incl hm
  have hT : entries T ∘ pick = x := by
    funext ⟨i,j⟩
    fin_cases j <;> rfl
  rw [aeval_rename, hT] at hz
  rw [map_zero, eval_map]
  exact hz

#print axioms exceptionKernelChart
end Q484.Crystal

