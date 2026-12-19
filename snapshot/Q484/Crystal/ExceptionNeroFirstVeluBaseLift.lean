import Q484.Crystal.ExceptionNeroFirstPeriodLocal
import Q484.MixedSlots.FirstPeriodVeluDF

namespace Q484.Crystal.NeroFirstCopy
open Filter Topology Q484.MixedSlots

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
  (ex : ℂ →+ G) (ey : ℂ →+ H)

theorem firstVeluBaseLift (a : ℂ) (onto : Function.Surjective ex)
    (period : ∀ z, ex z = 0 → ey (a*z) = 0) :
    ∃ base : G →+ H, ∀ z, ey (a*z) = base (ex z) := by
  choose s hs using onto
  have agree (z : ℂ) : ey (a*z) = ey (a*s (ex z)) := by
    have h := period (z - s (ex z)) (by rw [map_sub, hs, sub_self])
    rw [mul_sub, map_sub] at h
    exact sub_eq_zero.mp h
  refine ⟨{ toFun := fun x => ey (a*s x)
            map_zero' := period _ (hs 0)
            map_add' := ?_ }, agree⟩
  intro x y
  have h := agree (s x + s y)
  rw [map_add ex, hs, hs, mul_add, map_add ey] at h
  exact h.symm

theorem firstVeluBaseLocal (a : ℂ) (base : G →+ H)
    (near : ∀ᶠ z in 𝓝 (0 : ℂ), ey (a*z) = base (ex z)) :
    ∀ z, ey (a*z) = base (ex z) := by
  intro z
  have lim : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹*z) atTop (𝓝 (0 : ℂ)) := by
    have cont : Continuous (fun r : ℝ => (r : ℂ)*z) := by fun_prop
    simpa [Function.comp_def, one_div] using
      (cont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,hn⟩ := (lim.eventually near).exists
  have step : (n+1) • (((n : ℂ) + 1)⁻¹*z) = z := by
    rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel_left₀ (by exact_mod_cast Nat.succ_ne_zero n) z
  have row (x : ℂ) : (n+1) • (a*x) = a*((n+1) • x) := by
    simp only [nsmul_eq_mul]
    ring
  have h := congrArg (fun y : H => (n+1) • y) hn
  simpa only [← map_nsmul, row, step] using h

theorem firstVeluBaseDF {F : Type*} [Field F] [Algebra F ℂ]
    (A : Matrix (Fin 2) (Fin 2) F) (m : ℕ) (zeroEntry : A 0 1 = 0)
    (base : G →+ H)
    (graph : ∀ z, ey (algebraMap F ℂ ((m : F)*A 0 0)*z) = base (ex z)) :
    ∀ v, ey (firstPeriodVeluDF A m v).1 = base (ex v.1) := by
  intro v
  simpa [firstPeriodVeluDF, zeroEntry] using graph v.1

#print axioms firstVeluBaseLift
#print axioms firstVeluBaseLocal
#print axioms firstVeluBaseDF
end Q484.Crystal.NeroFirstCopy
