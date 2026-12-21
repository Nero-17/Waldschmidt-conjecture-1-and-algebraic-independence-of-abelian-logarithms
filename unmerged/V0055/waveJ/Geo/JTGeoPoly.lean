import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Tactic.Ring

namespace Q484.Main
open MvPolynomial

variable {σ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Polynomial evaluation preserves coordinatewise congruence. -/
theorem geo_aeval_sub_mem (J : Ideal S) (x y : σ → S)
    (h : ∀ i, x i - y i ∈ J) (p : MvPolynomial σ R) :
    aeval x p - aeval y p ∈ J := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact J.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    rw [show aeval x p * x i - aeval y p * y i =
      x i * (aeval x p - aeval y p) + aeval y p * (x i - y i) by ring]
    exact J.add_mem (J.mul_mem_left _ hp) (J.mul_mem_left _ (h i))

theorem geo_aeval_sub_mem_span (x y : σ → S) (p : MvPolynomial σ R) :
    aeval x p - aeval y p ∈ Ideal.span (Set.range fun i => x i - y i) := by
  exact geo_aeval_sub_mem (Ideal.span (Set.range fun k => x k - y k)) x y (fun i => Ideal.subset_span (Set.mem_range_self i)) p

/-- A polynomial vanishing at the second point takes values in the
coordinate difference ideal at the first. -/
theorem geo_aeval_mem_span_of_vanish (x y : σ → S) (p : MvPolynomial σ R)
    (hy : aeval y p = 0) :
    aeval x p ∈ Ideal.span (Set.range fun i => x i - y i) := by
  simpa only [hy, sub_zero] using geo_aeval_sub_mem_span x y p

/-- Restriction to the scheme-theoretic zero fibre of the graph chart. -/
theorem geo_minor_mem_span_of_fibre {ι : Type*} (X Z : ι → S)
    (Y Y₀ : σ → S) (i j : ι)
    (hf : Ideal.Quotient.mk (Ideal.span (Set.range fun k => Y k - Y₀ k))
      (X i * Z j - X j * Z i) = 0) :
    X i * Z j - X j * Z i ∈ Ideal.span (Set.range fun k => Y k - Y₀ k) :=
  Ideal.Quotient.eq_zero_iff_mem.mp hf

#print axioms geo_minor_mem_span_of_fibre
#print axioms geo_aeval_mem_span_of_vanish
end Q484.Main
