import Q484.Signed.CMMarkCorrection
import Q484.Local.CorrectedReceive
import Q484.HeightGrid.MarkDyadic
import Q484.Local.EnvelopeIdeal
import Q484.Criterion.GreedyFactors

namespace Q484.Signed
open Q484.Division Q484.HeightGrid Q484.Smooth Q484.Local Q484.Tensor NumberField IsDedekindDomain MvPolynomial

variable {F I G D V Ξ : Type} [Field F] [NumberField F]


variable [DecidableEq G] [DecidableEq D] {t : G → ℕ} {T B c : ℕ}
    (idx : I ≃ Σ g, Fin (t g) × D) (U : ∀ g, Matrix (Fin c) (Fin (t g)) F)
    (bad : ∀ g, FinitePlace F → Finset (Fin (t g))) (M : G → FinitePlace F → ℝ)
    (ht : ∀ g, t g ≤ T) (hc : ∀ g l, (bad g l).card ≤ c) (hm : ∀ g l, 1 ≤ M g l)
    (hv : ∀ g (l : FinitePlace F) h j,
      l (rowLagrange (rowNode F) (bad g l) c h j - U g h j) ≤ (l ((2 : F)^B))⁻¹ / M g l)

include ht hc hm hv in
set_option maxHeartbeats 1600000 in

theorem chosen_T_bound {K : Type} [Field K] [NumberField K] [Algebra K F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (v : ↥(primesOverFinset place (𝓞 F)))
    (i j : I) :
    ‖algebraMap F (Q484.Division.receiveField F p place v)
      (sumGrid idx (fun g => reindexedCorrection (Equiv.refl _) (U g)) i j)‖ ≤
      max ((T.factorial : ℝ)^c) ((if p = 2 then (2:ℝ) else 1)^B) := by
  let C₀ := sumGrid idx (fun g => reindexedCorrection (Equiv.refl _) (U g))

  let l := FinitePlace.mk (Q484.Division.vPrime (NeZero.ne place) v)
  have bound : l (C₀ i j) ≤ max (l ((T.factorial : F)^c))⁻¹ (l ((2 : F)^B))⁻¹ := by
    have hna : IsNonarchimedean l := fun x y => map_add_le_max l x y
    have hn (n : ℕ) : l (n : F) ≤ 1 := hna.apply_natCast_le_one (by simp) (map_one l)
    have ha : l ((2 : F)^B) ≤ 1 := by simpa using hn (2^B)
    have pa : 0 < l ((2 : F)^B) := l.val.pos (pow_ne_zero B (by norm_num : (2 : F) ≠ 0))
    let R := max (l ((T.factorial : F)^c))⁻¹ (l ((2 : F)^B))⁻¹
    have hr : 1 ≤ R := le_max_of_le_right (by rw [← one_div,le_div_iff₀ pa,one_mul]; exact ha)
    have hu (g : G) (a b) : l (U g a b) ≤ R := by
      refine (receiving_approx_finite (U g) (bad g) (M g) B (hc g) (hv g) l a b).trans
        (max_le_max ?_ (div_le_self (inv_nonneg.mpr pa.le) (hm g l)))
      exact finite_factorial_inv_le l (ht g) c
    have hC : l (C₀ i j) ≤ R := by
      letI := l.val.toNormedField
      exact (receiving_sumGrid_bound (c := fun _ => c) (RingHom.id F)
        (fun x y => map_add_le_max l x y) idx U R (zero_le_one.trans hr) hu i j).trans
        (max_eq_right hr).le

    exact hC
  have clear (d : F) (hd : d ≠ 0) (h : l (C₀ i j) ≤ (l d)⁻¹) :
      ‖algebraMap F (Q484.Division.receiveField F p place v) (C₀ i j)‖ ≤
      ‖algebraMap F (Q484.Division.receiveField F p place v) d‖⁻¹ := by
    have he : ‖algebraMap F (Q484.Division.receiveField F p place v) (C₀ i j * d)‖ ≤ (2:ℝ)^(0:ℝ) := by
      apply receiveWeighted p place v _ 0
      simp only [receivingCost,mul_zero,Real.rpow_zero]
      change l _ ≤ 1
      rw [map_mul]
      exact (le_div_iff₀ (l.val.pos hd)).mp (by rw [one_div]; exact h)
    rw [map_mul,norm_mul,Real.rpow_zero] at he
    rw [← one_div,le_div_iff₀ (norm_pos_iff.mpr ((map_ne_zero_iff _ (algebraMap F
      (Q484.Division.receiveField F p place v)).injective).mpr hd))]
    exact he
  rcases le_max_iff.mp bound with h | h
  · apply le_max_of_le_left
    have hn := pow_pos (Nat.factorial_pos T) c
    have hn' : ((T.factorial^c : ℕ):F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have he := clear _ hn' (by rw [Nat.cast_pow]; exact h)
    rw [map_natCast] at he
    simpa using he.trans (padic_integer_inverse_le p hn)
  · apply le_max_of_le_right
    have he := clear _ (pow_ne_zero B (two_ne_zero : (2:F) ≠ 0)) h
    rw [map_pow,norm_pow,receive_two p place v,inv_pow,inv_inv] at he
    exact he
#print axioms chosen_T_bound
end Q484.Signed
