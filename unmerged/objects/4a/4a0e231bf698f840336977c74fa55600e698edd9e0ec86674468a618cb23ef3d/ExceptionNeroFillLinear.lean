import Q484.Crystal.ExceptionNeroPhysicalDegree

namespace Q484.Crystal

/-- Extend the extra coordinate slots to arbitrary linear rows while
leaving the complete common factor untouched. -/
theorem exceptionNeroFillLinear {K I : Type} [Field K] [Fintype I] {m : I → ℕ}
    (S : Submodule K ((I → NeroSL K) → K)) (F : (I → NeroSL K) → K)
    (w : ∀ i, Fin (m i) → Fin 2 → K)
    (ρ : ∀ i, Fin (m i) → (Fin 2 → K) →ₗ[K] K)
    (h : ∀ e : ∀ i, Fin (m i) → Fin 2,
      (fun g : I → NeroSL K => F g * ∏ i, neroPhysicalP (w i) (e i) (g i)) ∈ S) :
    (fun g : I → NeroSL K => F g * ∏ i, ∏ j, ρ i j ((g i).val.mulVec (w i j))) ∈ S := by
  classical
  let c (i : I) (j : Fin (m i)) (a : Fin 2) := ρ i j (Pi.single a 1)
  have split (i : I) (j : Fin (m i)) (v : Fin 2 → K) :
      ρ i j v = ∑ a, c i j a * v a := by
    have e : v = ∑ a : Fin 2, v a • Pi.single a (1 : K) := by
      funext r
      simp [Finset.sum_apply, Pi.single_apply]
    exact (congrArg (ρ i j) e).trans (by
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm])
  let C (i : I) (e : Fin (m i) → Fin 2) := ∏ j, c i j (e j)
  have block (i : I) (g : NeroSL K) :
      (∏ j, ρ i j (g.val.mulVec (w i j))) =
        ∑ e : Fin (m i) → Fin 2, C i e * neroPhysicalP (w i) e g := by
    simp_rw [split]
    rw [Fintype.prod_sum (κ := fun _ : Fin (m i) => Fin 2)
      (fun j a => c i j a * g.val.mulVec (w i j) a)]
    simp only [C, neroPhysicalP, Finset.prod_mul_distrib]
  have mem : (∑ e : ∀ i, Fin (m i) → Fin 2,
      (∏ i, C i (e i)) • (fun g : I → NeroSL K =>
        F g * ∏ i, neroPhysicalP (w i) (e i) (g i))) ∈ S :=
    S.sum_mem fun e _ => S.smul_mem _ (h e)
  convert mem using 1
  funext g
  simp_rw [block]
  rw [Fintype.prod_sum (κ := fun i => Fin (m i) → Fin 2)
    (fun i e => C i e * neroPhysicalP (w i) e (g i)), Finset.mul_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun e _ => by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
    ring

#print axioms exceptionNeroFillLinear
end Q484.Crystal

