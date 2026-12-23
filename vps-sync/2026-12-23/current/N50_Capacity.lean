import N50_Sweep
import N50_Boundary
import Q484.Spectral.LatticeInputSize
namespace Q484.Spectral
open Finset
open scoped Classical
noncomputable section
attribute [local instance] FixedPorts.positive LatticePorts.positive
variable {r R : ℕ} {J : Type} [Fintype J] (P : J → FixedPorts r R)
    {g : Fin r → ℝ} (c : PortChoice P g)

def n50Capacity : ℝ :=
  ∑ a, (((P a).sites.card - 1 : ℕ) : ℝ) *
    ((((reachedChecks R (P a).sites).card - R ^ r : ℕ) : ℝ) *
      (R : ℝ)^3 * Real.logb 2 (P a).m)

theorem n50_capacity_eq :
    sweepCapacity R (fun a => (P a).sites) (fun a => Real.logb 2 (P a).m) c.star =
      n50Capacity P :=
  sweepCapacity_eq R _ _ _ c.mem

theorem n50_input_card :
    (Fintype.card (latticeInputs (chamberPorts P c)) : ℝ) = 2 ^ n50Capacity P := by
  rw [← n50_capacity_eq P c]
  unfold latticeInputs sweepCapacity
  rw [Fintype.card_pi, Nat.cast_prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2)]
  refine prod_congr rfl fun a _ => ?_
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi, Nat.cast_pow, Nat.cast_prod,
    ← Finset.sum_attach, Real.rpow_sum_of_pos (by norm_num : (0:ℝ) < 2), ← Finset.prod_pow]
  simp only [Finset.attach_eq_univ]
  refine prod_congr rfl fun j _ => ?_
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe, card_product, card_univ,
    Fintype.card_fin, Nat.cast_pow, ← pow_mul]
  rw [mul_comm _ (Real.logb 2 ((P a).m : ℝ)), Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≠ 1)
      (show 0 < ((P a).m : ℝ) by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (P a).m))]
  all_goals rfl

include c in
theorem n50_capacity_bound (hR : 0 < R) :
    n50Capacity P ≤ (∑ a, ((P a).sites.card : ℝ) * r * Real.logb 2 (P a).m) *
      ((Fintype.card (LatticeCell r R) / R : ℕ) : ℝ) := by
  rw [← n50_capacity_eq P c, (n50_counts r R hR).2, Nat.cast_pow]
  apply sweepCapacity_bound
  intro a
  apply Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (P a).m)

theorem n50_input_empty [IsEmpty J] :
    n50Capacity P = 0 ∧ Fintype.card (latticeInputs (chamberPorts P c)) = 1 := by
  constructor
  · simp [n50Capacity]
  · have h := n50_input_card P c
    simp only [n50Capacity, Finset.univ_eq_empty, Finset.sum_empty, Real.rpow_zero] at h
    exact_mod_cast h

end
end Q484.Spectral
