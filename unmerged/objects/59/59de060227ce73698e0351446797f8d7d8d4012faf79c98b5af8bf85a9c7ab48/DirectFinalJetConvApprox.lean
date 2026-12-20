import Q484.SignedFull.JetTransportProductCoeff
import Q484.MixedFull.JetConvolution
namespace Q484.CrystalFull
open Q484.Mixed Q484.Smooth Q484.Arch Matrix
variable {K Y R : Type} [NormedField K] [IsUltrametricDist K] [CommSemiring R]
    [DecidableEq Y] {n J : ℕ}
set_option backward.isDefEq.respectTransparency false in
theorem productJet_conv_approx (ψ : R →+* K)
    (a b : Y → (Fin n → ℕ) → K) (p q : Y → (Fin n → ℕ) → R)
    {ε B A δ : ℝ} (he : 0 ≤ ε) (hb : 0 ≤ B)
    (hh : ∀ t m, (∑ k, m k) < J → ‖a t m‖ ≤ A)
    (hdiff : ∀ t m, (∑ k, m k) < J → ‖b t m - ψ (q t m)‖ ≤ δ)
    (ha : ∀ t m, (∑ k, m k) < J → ‖a t m - ψ (p t m)‖ ≤ ε)
    (hq : ∀ t m, (∑ k, m k) < J → ‖ψ (q t m)‖ ≤ B)
    (i j : JetIndex n J × Y) :
    ‖productJet J (fun t => jetConvolution (a t) (b t)) i j -
      ψ (productJet J (fun t => jetConvolution (p t) (q t)) i j)‖ ≤ max (A*δ) (ε*B) := by
  simp only [productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
  split
  · simp only [jetConvolution, map_sum, map_mul, Function.comp_apply, ← Finset.sum_sub_distrib]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((mul_nonneg he hb).trans (le_max_right _ _))
    intro m hm
    have hd : (∑ k, (i.1.val-j.1.val) k) < J :=
      lt_of_le_of_lt (Finset.sum_le_sum fun k _ => Nat.sub_le (i.1.val k) (j.1.val k)) i.1.property
    have hl : (∑ k, (i.1.val-j.1.val-m) k) < J :=
      lt_of_le_of_lt (Finset.sum_le_sum fun k _ => Nat.sub_le ((i.1.val-j.1.val) k) (m k)) hd
    have hr : (∑ k, m k) < J :=
      lt_of_le_of_lt (Finset.sum_le_sum fun k _ => (Finset.mem_Iic.mp hm) k) hd
    rw [show ∀ x y z w : K, x*y-z*w = x*(y-w)+(x-z)*w by intros; ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul (hh j.2 _ hl) (hdiff j.2 _ hr) (norm_nonneg _) ((norm_nonneg _).trans (hh j.2 _ hl))
    · rw [norm_mul]
      exact mul_le_mul (ha j.2 _ hl) (hq j.2 m hr) (norm_nonneg _) he
  · simpa using (mul_nonneg he hb).trans (le_max_right (A*δ) _)
#print axioms productJet_conv_approx
end Q484.CrystalFull
