import Q484.Crystal.ExceptionNeroSquareMove

namespace Q484.Crystal
noncomputable section
variable {d₀ : ℕ}

def neroSquareProbe (P : Matrix (Fin 2) (Fin d₀) ℂ) (r : Fin 2) :
    ((Fin 2 → Fin d₀) → ℂ) →ₗ[ℂ] ℂ :=
  ∑ i, ∑ j, (P r i * P r j) • LinearMap.proj ![i,j]

theorem neroSquareProbePure (P : Matrix (Fin 2) (Fin d₀) ℂ) (r : Fin 2)
    (v : Fin d₀ → ℂ) :
    neroSquareProbe P r (fun w => v (w 0) * v (w 1)) =
      P.mulVec v r * P.mulVec v r := by
  simp only [neroSquareProbe, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp; ring

theorem neroSquareProbeRead (W : Fin 3 → Matrix (Fin d₀) (Fin 2) ℂ)
    (P : Matrix (Fin 2) (Fin d₀) ℂ) (hP : ∀ a, P * W a = if a = 0 then 1 else 0)
    (α : Fin 3 → ℂ) (u : Fin 3 → Fin 2 → ℂ) (r : Fin 2) :
    neroSquareProbe P r (fun w => ∑ a, α a *
      ((W a).mulVec (u a) (w 0) * (W a).mulVec (u a) (w 1))) =
      α 0 * (u 0 r * u 0 r) := by
  have eq : (fun w : Fin 2 → Fin d₀ => ∑ a, α a *
      ((W a).mulVec (u a) (w 0) * (W a).mulVec (u a) (w 1))) =
      ∑ a, α a • (fun w : Fin 2 → Fin d₀ =>
        (W a).mulVec (u a) (w 0) * (W a).mulVec (u a) (w 1)) := by
    funext w
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [eq, map_sum]
  simp only [map_smul, smul_eq_mul, neroSquareProbePure, Matrix.mulVec_mulVec, hP]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp
  · intro a _ ha
    simp [ha]

theorem exceptionNeroSquareIndependent (W : Fin 3 → Matrix (Fin d₀) (Fin 2) ℂ)
    (P : Matrix (Fin 2) (Fin d₀) ℂ) (hP : ∀ a, P * W a = if a = 0 then 1 else 0)
    (α : Fin 3 → ℂ) (ha : α 0 ≠ 0) (v : Fin 3 → Fin 2 → ℂ) (hv : v 0 ≠ 0)
    (Y : (Fin 3 × Fin 5 → ℂ) → (Fin 2 → Fin d₀) → ℂ)
    (hY : ∀ z w, Y z w = ∑ a, α a *
      ((W a).mulVec ((fiveShears (fun j => z (a,j))).mulVec (v a)) (w 0) *
       (W a).mulVec ((fiveShears (fun j => z (a,j))).mulVec (v a)) (w 1))) :
    ∃ z₀ z₁, LinearIndependent ℂ ![Y z₀, Y z₁] := by
  obtain ⟨b,hb⟩ := exceptionNeroSquareMove (v 0) ![1,0] hv (by
    intro h
    have := congrFun h 0
    simpa using this)
  obtain ⟨c,hc⟩ := exceptionNeroSquareMove (v 0) ![0,1] hv (by
    intro h
    have := congrFun h 1
    simpa using this)
  let z (t : Fin 5 → ℂ) : Fin 3 × Fin 5 → ℂ := fun k => t k.2
  have read (t : Fin 5 → ℂ) (r : Fin 2) :
      neroSquareProbe P r (Y (z t)) =
        α 0 * ((fiveShears t).mulVec (v 0) r * (fiveShears t).mulVec (v 0) r) := by
    rw [funext (hY (z t))]
    exact neroSquareProbeRead W P hP α (fun a => (fiveShears t).mulVec (v a)) r
  refine ⟨z b, z c, Fintype.linearIndependent_iff.mpr ?_⟩
  intro f hf r
  have hr := congrArg (neroSquareProbe P r) hf
  simp only [Fin.sum_univ_two, map_add, map_smul, map_zero, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, read, hb, hc] at hr
  fin_cases r <;> simpa [ha] using hr

#print axioms exceptionNeroSquareIndependent
end
end Q484.Crystal
