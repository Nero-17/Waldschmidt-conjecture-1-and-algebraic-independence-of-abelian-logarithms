import Q484.Crystal.ExceptionNeroFirstPeriodPair

namespace Q484.Crystal.NeroFirstCopy
open Filter Topology

theorem firstPeriodLocal {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (e : ℂ × ℂ →+ G) (e' : ℂ × ℂ →+ H) (f : G →+ H)
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (near : ∀ᶠ v : ℂ × ℂ in 𝓝 0,
      e' (A 0 0*v.1 + A 0 1*v.2,A 1 0*v.1 + A 1 1*v.2) = f (e v)) :
    ∀ z w, e' (A 0 0*z + A 0 1*w,A 1 0*z + A 1 1*w) = f (e (z,w)) := by
  intro z w
  have small : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have lim : Tendsto (fun n : ℕ => (((n : ℂ) + 1)⁻¹*z,((n : ℂ) + 1)⁻¹*w))
      atTop (𝓝 (0 : ℂ × ℂ)) := by
    have cont : Continuous (fun r : ℝ => ((r : ℂ)*z,(r : ℂ)*w)) := by fun_prop
    change Tendsto _ atTop (𝓝 ((0 : ℂ), (0 : ℂ)))
    simpa [Function.comp_def, one_div] using
      (cont.tendsto 0).comp small
  obtain ⟨n,hn⟩ := (lim.eventually near).exists
  have step (x : ℂ) : (n+1) • (((n : ℂ) + 1)⁻¹*x) = x := by
    rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact mul_inv_cancel_left₀ hne x
  have row (a b : ℂ) :
      (n+1) • (a * (((n : ℂ) + 1)⁻¹*z) + b * (((n : ℂ) + 1)⁻¹*w)) = a*z+b*w := by
    calc
      _ = a * ((n+1) • (((n : ℂ) + 1)⁻¹*z)) +
          b * ((n+1) • (((n : ℂ) + 1)⁻¹*w)) := by
            simp only [nsmul_eq_mul]
            ring
      _ = _ := by rw [step, step]
  have eq := congrArg (fun y : H => (n+1) • y) hn
  simpa only [← map_nsmul, Prod.smul_mk, row, step] using eq

#print axioms firstPeriodLocal
end Q484.Crystal.NeroFirstCopy
