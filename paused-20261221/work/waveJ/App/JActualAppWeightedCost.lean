import JActualAppPositiveSum
import Q484.Spectral.LaurentNodes
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 1500000

theorem actualWeightedCost29 {S I : Type} [Fintype S] [Nontrivial S] [Fintype I] [Nonempty I]
    (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (p : S → ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)]
    (Z : (∀ i, D i) → ℂ) (w : I → ℂ) (V : I → (∀ i, D i) → ℂ)
    (expand : Z = ∑ i, w i • V i) (M : ℝ) (hm : 0 ≤ M)
    (single : ∀ i, f.cost S p D (V i) ≤ M) :
    let a := f.cost S p (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2))
    f.cost S p D Z ≤ M + a * (log (Fintype.card I) / log 2) := by
  intro a
  have net := targetGeometry completeOrdinaryTargetsN6 (fun _ ht => ht.1)
  obtain ⟨Q,t,hn⟩ := net.normal f hf S p
  have ht : t = a := hn.selector rfl
  subst t
  have hcost := actualImageLog29 f hf p Q a hn D
  rw [hcost Z]
  have hp : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hcard : 0 ≤ log (Fintype.card I) / log 2 :=
    div_nonneg (log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := I)))) h2.le
  rcases hn.nonneg.eq_or_lt with hz | ha
  · rw [← hz, zero_mul, zero_mul, add_zero]
    exact hm
  by_cases hz : Z = 0
  · rw [hz, Q.zero]
    simpa [logb] using add_nonneg hm (mul_nonneg ha.le hcard)
  have one := ordinary_one_le Z hz (Q.value D) (Q.value (fun _ => Unit)) (Q.mono _ _) Q.unit
  have sample (i : I) : Q.value D (w i • V i) ≤ exp (M * log 2 / a) := by
    refine (Q.scalar D (w i) (V i)).trans ?_
    rcases (Q.nonneg D (V i)).eq_or_lt with h | h
    · rw [← h]
      exact (exp_pos _).le
    have h₁ := single i
    rw [hcost (V i)] at h₁
    unfold logb at h₁
    rw [← Real.log_le_log_iff h (exp_pos _), Real.log_exp, le_div_iff₀ ha]
    rw [← mul_div_assoc, div_le_iff₀ h2] at h₁
    rwa [mul_comm]
  have upper : Q.value D Z ≤ (Fintype.card I : ℝ) * exp (M * log 2 / a) := by
    rw [expand]
    refine (spectral_sum_le (d := D) (fun i => w i • V i) (Q.value D)
      (Q.value (fun j => I × D j)) (Q.mono _ _) (Q.add D I)).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => sample i)
  have hlog := log_le_log (zero_lt_one.trans_le one) upper
  rw [Real.log_mul hp.ne' (exp_pos _).ne', log_exp] at hlog
  unfold logb
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog h2.le) ha.le).trans_eq ?_
  field_simp [ha.ne', h2.ne']
  <;> ring

theorem actualWeightedCount29 {J : Type} [Fintype J] [Nonempty J]
    {L N : ℕ} {a U : ℝ} (hL : L ≤ 2^N) (hJ : Fintype.card J ≤ 2^N)
    (ha : 0 ≤ a) (ha2 : a ≤ 2) (hU : 1 ≤ U) (hN : (N:ℝ) ≤ U) :
    a * (log (Fintype.card ((Fin (2*L+1) × Bool) × J)) / log 2) ≤ 10*U := by
  have hj : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have hlog : log (Fintype.card J) / log 2 ≤ (N : ℝ) := by
    rw [div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2)), ← log_pow]
    exact log_le_log hj (by exact_mod_cast hJ)
  rw [Fintype.card_prod, Nat.cast_mul, log_mul (by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    positivity) hj.ne', add_div, Fintype.card_prod, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_ofNat, log_mul (by rw [Fintype.card_fin]; positivity)
      (by norm_num), add_div, div_self (log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  refine (mul_le_mul_of_nonneg_left (show
    log (Fintype.card (Fin (2*L+1))) / log 2 + 1 + log (Fintype.card J) / log 2 ≤
      5*U by linarith [laurentNodes_log hL]) ha).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right ha2 (show 0 ≤ U by linarith)]

#print axioms actualWeightedCost29
#print axioms actualWeightedCount29
end Q484.Spectral
