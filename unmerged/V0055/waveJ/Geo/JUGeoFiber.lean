import JTGeoPoly
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Q484.Main

variable {ι σ S : Type*} [CommRing S] [Fintype σ]

theorem geo_chart_coefficients (d : σ → S) (a : S)
    (ha : a ∈ Ideal.span (Set.range d)) :
    ∃ c : σ → S, a = ∑ k, c k * d k := by
  classical
  induction ha using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨i, rfl⟩ := hb
    refine ⟨fun k => if k = i then 1 else 0, ?_⟩
    simp [ite_mul]
  | zero => exact ⟨fun _ => 0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨e, he⟩ := hb
    exact ⟨fun k => c k + e k, by rw [hc, he]; simp only [add_mul, Finset.sum_add_distrib]⟩
  | smul r b _ hb =>
    obtain ⟨c, hc⟩ := hb
    exact ⟨fun k => r * c k, by rw [hc, smul_eq_mul, Finset.mul_sum]; simp only [mul_assoc]⟩

theorem geo_minor_sum_of_fibre (X Z : ι → S) (Y Y₀ : σ → S) (i j : ι)
    (hf : Ideal.Quotient.mk (Ideal.span (Set.range fun k => Y k - Y₀ k))
      (X i * Z j - X j * Z i) = 0) :
    ∃ c : σ → S, X i * Z j - X j * Z i = ∑ k, c k * (Y k - Y₀ k) :=
  geo_chart_coefficients (fun k => Y k - Y₀ k) _
    (geo_minor_mem_span_of_fibre X Z Y Y₀ i j hf)

#print axioms geo_minor_sum_of_fibre
end Q484.Main
