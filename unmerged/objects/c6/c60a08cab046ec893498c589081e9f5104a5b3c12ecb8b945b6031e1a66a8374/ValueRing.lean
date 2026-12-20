import Q484.HeightGrid.HValue

namespace Q484.HeightDisk
open Q484.HeightGrid PowerSeries
noncomputable section
variable {K : Type*} [NormedField K]

def valueRing (q : K) : Subring (PowerSeries K) where
  carrier := {P | Summable (fun n : ℕ => ‖P.coeff n * q ^ n‖)}
  zero_mem' := by simp
  one_mem' := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp [coeff_one, show n ≠ 0 by simpa using hn]
  neg_mem' := by
    intro P h
    change Summable (fun n : ℕ => ‖(-P).coeff n * q ^ n‖)
    simpa only [map_neg, neg_mul, norm_neg] using
      (show Summable (fun n : ℕ => ‖P.coeff n * q ^ n‖) from h)
  add_mem' := by
    intro P Q hp hq
    change Summable (fun n : ℕ => ‖P.coeff n * q ^ n‖) at hp
    change Summable (fun n : ℕ => ‖Q.coeff n * q ^ n‖) at hq
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hp.add hq)
    rw [map_add, add_mul]
    exact norm_add_le _ _
  mul_mem' := by
    intro P Q hp hq
    change Summable (fun n : ℕ => ‖P.coeff n * q ^ n‖) at hp
    change Summable (fun n : ℕ => ‖Q.coeff n * q ^ n‖) at hq
    have hs := summable_sum_mul_antidiagonal_of_summable_mul
      (summable_mul_of_summable_norm hp.norm hq.norm)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
    rw [coeff_mul, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij hij => ?_)
    have hn : ij.1 + ij.2 = n := by simpa using hij
    rw [← norm_mul, ← hn, pow_add]
    exact le_of_eq (congrArg norm (by ring))

theorem X_mem_valueRing (q : K) : X ∈ valueRing q := by
  apply summable_of_ne_finset_zero (s := {1})
  intro n hn
  simp [coeff_X, show n ≠ 1 by simpa using hn]

theorem C_mem_valueRing (q a : K) : C a ∈ valueRing q := by
  apply summable_of_ne_finset_zero (s := {0})
  intro n hn
  simp [coeff_C, show n ≠ 0 by simpa using hn]

variable [CompleteSpace K]
def valueHom (q : K) : valueRing q →+* K where
  toFun P := hValue P.val q
  map_zero' := by change hValue 0 q = 0; simp [hValue]
  map_one' := by
    change hValue 1 q = 1
    unfold hValue
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [coeff_one, hn]
  map_mul' P Q := hValue_mul P.property Q.property
  map_add' P Q := by
    change hValue (P.val + Q.val) q = hValue P.val q + hValue Q.val q
    have hp : Summable (fun n : ℕ => ‖P.val.coeff n * q ^ n‖) := P.property
    have hq : Summable (fun n : ℕ => ‖Q.val.coeff n * q ^ n‖) := Q.property
    simp only [hValue, map_add, add_mul]
    exact hp.of_norm.tsum_add hq.of_norm

@[simp] theorem valueHom_X (q : K) : valueHom q ⟨X, X_mem_valueRing q⟩ = q := by
  change hValue X q = q
  unfold hValue
  rw [tsum_eq_single 1]
  · simp [coeff_X]
  · intro n hn; simp [coeff_X, hn]

@[simp] theorem valueHom_C (q a : K) : valueHom q ⟨C a, C_mem_valueRing q a⟩ = a := by
  change hValue (C a) q = a
  unfold hValue
  rw [tsum_eq_single 0]
  · simp [coeff_C]
  · intro n hn; simp [coeff_C, hn]
end
end Q484.HeightDisk
