import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

namespace Q484.PackSeven
open MeasureTheory
open scoped ComplexConjugate

/- N6Kodaira 的加权配对传输在每个图内调用 n6AtlasPairDensity。
   实际平凡化须给出同一坐标 e 和因子 r 的模长 hr 以及两项表示 hs、ht。
   换元时用 n6AtlasPairDensityMeasurable 处理目标图上的限制测度，
   连续性 hF、hG、ha 由该图的代表和度量提供。 -/
theorem n6AtlasPairDensity {X V : Type*} (U : Set X) (e : X → V)
    (r : X → ℂ) (a : V → ℝ) (M : ℕ) (s t : X → ℂ) (F G : V → ℂ)
    (hr : ∀ x ∈ U, ‖r x‖ = a (e x) ^ M)
    (hs : ∀ x ∈ U, s x = r x * F (e x))
    (ht : ∀ x ∈ U, t x = r x * G (e x)) :
    ∀ x ∈ U, s x * conj (t x) =
      F (e x) * conj (G (e x)) * ((a (e x) ^ (2*M) : ℝ) : ℂ) := by
  intro x hx
  rw [hs x hx, ht x hx, map_mul]
  calc
    _ = F (e x) * conj (G (e x)) * (r x * conj (r x)) := by ring
    _ = _ := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hr x hx,
        ← pow_mul, Nat.mul_comm M 2]

theorem n6AtlasPairDensityMeasurable {V : Type*} [TopologicalSpace V]
    [MeasurableSpace V] [BorelSpace V] (F G : V → ℂ) (a : V → ℝ) (M : ℕ)
    (hF : Continuous F) (hG : Continuous G) (ha : Continuous a)
    (μ : Measure V) (D : Set V) :
    AEStronglyMeasurable
      (fun y => F y * conj (G y) * ((a y ^ (2*M) : ℝ) : ℂ)) (μ.restrict D) := by
  have hc : Continuous (fun y => F y * conj (G y) * ((a y ^ (2*M) : ℝ) : ℂ)) :=
    (hF.mul (Complex.continuous_conj.comp hG)).mul
      (Complex.continuous_ofReal.comp (ha.pow (2*M)))
  exact hc.aestronglyMeasurable

#print axioms n6AtlasPairDensity
#print axioms n6AtlasPairDensityMeasurable
end Q484.PackSeven
