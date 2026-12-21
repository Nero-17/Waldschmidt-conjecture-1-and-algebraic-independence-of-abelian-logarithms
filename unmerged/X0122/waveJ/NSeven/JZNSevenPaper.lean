import JYNSevenPaper
import JYNSevenPlane
namespace Q484.Curve
open Polynomial
variable {F K : Type} [Field F] [Field K] [Algebra F K]
theorem n7_derivation_aeval_zero (E : Derivation F K K) (t : K)
    (he : E t = 0) (p : F[X]) : E (aeval t p) = 0 := by
  change E (eval₂ (algebraMap F K) t p) = 0
  rw [n7_derivation_eval_constant_coeff E (algebraMap F K)
    (fun a => E.map_algebraMap a) t p, he, mul_zero]
variable [CharZero K]
theorem n7_derivation_zero_at_transcendental (t : K)
    (ht : Transcendental F t) (h : Algebra.trdeg F K ≤ 1)
    (E : Derivation F K K) (he : E t = 0) : E = 0 := by
  ext u
  obtain ⟨P, hp, hd, hc⟩ := n7_simple_relation_at t u ht h
  refine n7_derivation_simple_root_coeff E u P ?_ hp hd
  intro i
  obtain ⟨p, hpi⟩ := hc i
  rw [← hpi]
  exact n7_derivation_aeval_zero E t he p
theorem n7_chart_derivation_finrank (t : K)
    (ht : Transcendental F t) (h : Algebra.trdeg F K ≤ 1)
    (D : Derivation F K K) (hd : D t = 1) :
    Module.finrank K (Derivation F K K) = 1 :=
  n7_derivation_finrank_one D t hd (n7_derivation_zero_at_transcendental t ht h)
end Q484.Curve
