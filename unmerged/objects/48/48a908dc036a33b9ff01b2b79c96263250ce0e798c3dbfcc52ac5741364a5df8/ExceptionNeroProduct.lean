import Q484.Crystal.ExceptionFourGroupUnit

namespace Q484.Crystal

theorem exceptionNeroProduct {K I : Type} [Field K] [Fintype I]
    {A B : I → Type} [∀ i, Fintype (A i)]
    (f : ∀ i, A i → B i → K) (hf : ∀ i, LinearIndependent K (f i)) :
    LinearIndependent K (fun a : ∀ i, A i => fun b : ∀ i, B i => ∏ i, f i (a i) (b i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc z
  have replace (s : Finset I) (g : ∀ i, A i → K)
      (hg : ∀ i ∉ s, ∃ b : B i, ∀ x, g i x = f i x b) :
      ∑ a : ∀ i, A i, c a * ∏ i, g i (a i) = 0 := by
    induction s using Finset.induction_on generalizing g with
    | empty =>
      choose b hb using fun i => hg i (Finset.notMem_empty _)
      simpa only [hb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        using congrFun hc b
    | @insert j s hj ih =>
      let v (x : A j) := ∑ a : ∀ i, A i,
        if a j = x then c a * ∏ i ∈ Finset.univ.erase j, g i (a i) else 0
      have expand (u : A j → K) :
          ∑ x, v x * u x = ∑ a : ∀ i, A i, c a *
            ∏ i, Function.update g j u i (a i) := by
        simp only [v, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Function.update_self]
        have he : (∏ i ∈ Finset.univ.erase j, Function.update g j u i (a i)) =
            ∏ i ∈ Finset.univ.erase j, g i (a i) := by
          exact Finset.prod_congr rfl fun i hi => by
            rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
        rw [he]
        simp [ite_mul, mul_assoc]
      have hz : ∑ x, v x • f j x = 0 := by
        funext b
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [expand (fun x => f j x b)]
        apply ih
        intro i hi
        by_cases e : i = j
        · subst i
          exact ⟨b, fun x => by rw [Function.update_self]⟩
        · rw [Function.update_of_ne e]
          exact hg i (by simp [e, hi])
      have hv := Fintype.linearIndependent_iff.mp (hf j) v hz
      simpa only [hv, zero_mul, Finset.sum_const_zero, Function.update_eq_self] using
        (expand (g j)).symm
  have h := replace Finset.univ (fun i x => if x = z i then 1 else 0)
    (fun i hi => (hi (Finset.mem_univ i)).elim)
  rw [Finset.sum_eq_single z] at h
  · simpa using h
  · intro a _ ha
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  · simp

#print axioms exceptionNeroProduct
end Q484.Crystal
