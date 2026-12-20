import Mathlib
import Q484.Unnumbered.AppABridge
namespace Q484.Tensor
open Q484.Stopping

theorem sepRankDrop {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (a : Fin n → Option κ → ℤ) (h : LinearIndependent ℂ (fun i => integralForm ℂ (a i)))
    (B : ℕ) (ha : ∀ i j, (a i j).natAbs ≤ B) (A : ℤ) (hA : A ≠ 0)
    (V W : Option κ → ℤ) (q : ℚ) (hq : |4*Real.pi^2 - q| < 1 / (q.den : ℝ)^2)
    (R : ℕ) (hR : (n+1)*n.factorial*B^n ≤ R) (δ : ℝ) (hδ : 0 ≤ δ)
    (hcost : Fintype.card (Option κ) * (R : ℝ) * δ < 1 / (2*(q.den : ℝ)))
    (hu : 2 * (|A| * (R : ℤ)) < (q.den : ℤ)) (s : Fin n → ℂ)
    (hd : ∀ i, ‖(((A • (Pi.single none 1 : Option κ → ℤ)) i : ℤ) : ℂ)*(2*Real.pi*Complex.I)^2 +
      V i*(2*Real.pi*Complex.I) + W i - ∑ j, s j * (a j i : ℂ)‖ ≤ δ) :
    integralForm ℂ (Pi.single none 1 : Option κ → ℤ) ∈
      Submodule.span ℂ (Set.range fun i => integralForm ℂ (a i)) ∧
    ¬ LinearIndependent ℂ (fun i => integralForm ℂ (fun j => a i (some j))) := by
  let X := (Pi.single none 1 : Option κ → ℤ)
  have hx : integralForm ℂ X ∈ Submodule.span ℂ (Set.range fun i => integralForm ℂ (a i)) := by
    by_contra hn
    have hi : LinearIndependent ℂ (fun i =>
        integralForm ℂ (Fin.cons (α := fun _ => Option κ → ℤ) X a i)) := by
      convert h.finCons hn using 1
      funext i
      cases i using Fin.cases <;> simp
    obtain ⟨F, hF, hz, hb⟩ := sep_minor_form a X hi B ha
    have hsize (i : Option κ) : |F (Pi.single i 1)| ≤ (R:ℤ) := by
      apply (hb _ (by intro j; simp only [Pi.single_apply]; split <;> norm_num)).trans
      exact_mod_cast hR
    have he : 2 * |F (A • X)| < (q.den : ℤ) := by
      rw [map_smul,smul_eq_mul,abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hsize none) (abs_nonneg A)) (by norm_num)) hu
    have hv := (sepDistance a (A • X) V W q hq R δ hδ hcost s hd F hz hsize he).1
    rw [map_smul,smul_eq_mul] at hv
    exact (mul_ne_zero hA hF) hv
  refine ⟨hx, ?_⟩
  intro hi
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  have he (j : κ) : ∑ i, c i * (a i (some j) : ℂ) = 0 := by
    have e := LinearMap.congr_fun hc (Pi.single (some j) 1)
    simpa [X,LinearMap.sum_apply,integralForm_apply,Pi.single_apply] using e
  have hz : ∀ i, c i = 0 := by
    apply Fintype.linearIndependent_iff.mp hi c
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, integralForm_apply,
      smul_eq_mul, Finset.mul_sum, ← mul_assoc, LinearMap.zero_apply]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, he]
  have e := LinearMap.congr_fun hc (Pi.single none 1)
  simp [X,hz,integralForm_apply,Pi.single_apply] at e

#print axioms sepRankDrop
end Q484.Tensor
