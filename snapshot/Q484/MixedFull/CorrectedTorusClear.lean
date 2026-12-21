import Q484.MixedFull.CorrectedTorusFinite
import Q484.HeightGrid.NodesCost

open NumberField IsDedekindDomain MvPolynomial
namespace Q484.HeightGrid
variable {F : Type} [Field F] [NumberField F]

theorem clearsGrid.of_finite {V : Type} {n : ℕ} {P : MvPolynomial V F}
    (hn : n ≠ 0) (h : ∀ (v : FinitePlace F) m, v (P.coeff m) ≤ (v (n : F))⁻¹) :
    clearsGrid n P := by
  classical
  have coeffs (m : V →₀ ℕ) :
      (C (n:F) * P).coeff m ∈ (algebraMap (𝓞 F) F).range := by
    rw [coeff_C_mul]
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro q
    have cmp : FinitePlace.mk q ((n:F) * P.coeff m) ≤ FinitePlace.mk q (1:F) := by
      rw [map_mul, map_one]
      have hp := (FinitePlace.mk q).val.pos (Nat.cast_ne_zero.mpr hn : (n:F) ≠ 0)
      exact (mul_le_mul_of_nonneg_left (h _ m) hp.le).trans (mul_inv_cancel₀ hp.ne').le
    rw [← map_one (q.valuation F)]
    rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding',
      FinitePlace.norm_embedding'] at cmp
    exact (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal q)).le_iff_le.mp
      (NNReal.coe_le_coe.mp cmp)
  choose b hb using coeffs
  refine ⟨∑ m ∈ (C (n:F) * P).support, monomial m (b m), ?_⟩
  rw [map_sum]
  conv_lhs => rw [MvPolynomial.as_sum (C (n:F) * P)]
  exact Finset.sum_congr rfl fun m _ => by rw [map_monomial, hb]

end Q484.HeightGrid

namespace Q484.Mixed
open Q484.HeightGrid
variable {F I T : Type} [Field F] [NumberField F] [Fintype I] [Fintype T] {d J N : ℕ}

theorem correctedTorusJet_clearsGrid (j cut : ℕ) (hN : N ≠ 0)
    (ζ : T → Fˣ) (hζ : ∀ i, (ζ i : F) ^ N = 1) (a : T → ℤ) (t : Fin d) (w : Fin d → ℤ)
    (k : Fin d → ℕ) (hk : (∑ i, k i) ≤ J) :
    clearsGrid (N ^ cut * cut.factorial * J.factorial * J.factorial)
      (correctedTorusJet I j N ζ a t (markedWeight I a t (fun i => (w i : F))) cut k) := by
  apply clearsGrid.of_finite
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hN)
      (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _)
  intro v m
  simpa only [Nat.cast_mul,map_mul,mul_inv] using correctedTorusJet_finite v j cut hN ζ hζ a t w k hk m

#print axioms clearsGrid.of_finite
#print axioms correctedTorusJet_clearsGrid
end Q484.Mixed
