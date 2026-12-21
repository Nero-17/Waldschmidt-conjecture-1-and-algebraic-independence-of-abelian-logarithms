import JTree1606Aux
import Q484.Tensor.ProbeNormalSelector
import Q484.Spectral.SpectrumBounded
namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Perimeter Real
open scoped Classical

theorem completeOrdinarySum1606 {S J : Type} [Fintype S] [Nontrivial S]
    [Fintype J] [Nonempty J] (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (p : S → ℝ × ℝ) {L M : ℝ} {U : Type} [Fintype U] (e : S ↪ U)
    (x : U → ℝ × ℝ) (he : ∀ i, x (e i) = p i) (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (D : S → Type) [∀ i, Fintype (D i)] (V : J → (∀ i, D i) → ℂ)
    (bound : ∀ j, f.cost S p D (V j) ≤ M) :
    f.cost S p D (∑ j, V j) ≤ M + L * (log (Fintype.card J) / log 2) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hJ : 1 ≤ (Fintype.card J : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card J from Fintype.card_pos)
  have hj := div_nonneg (log_nonneg hJ) h2.le
  have hr := add_nonneg hM (mul_nonneg tree.nonneg hj)
  by_cases hz : ∑ j, V j = 0
  · obtain ⟨T,ht,a,y,hy⟩ := hf
    rw [hz, hy.value, ht.1.zero, mul_zero]
    exact hr
  obtain ⟨Q,t,hn⟩ := (targetGeometry completeOrdinaryTargetsN6 (fun _ ht => ht.1)).normal f hf S p
  have htl : t ≤ L := (hn.selector rfl).le.trans (completeAuxCopy1606 f hf e x p he tree)
  rw [hn.value D _ hz]
  rcases hn.nonneg.eq_or_lt with ht | ht
  · rw [← ht, zero_mul]
    exact hr
  have hterm (j : J) : Q.value D (V j) ≤ exp (M * log 2 / t) := by
    by_cases hzero : V j = 0
    · have he := spectral_sum_le (fun _ : Empty => (0 : (∀ i, D i) → ℂ))
        (Q.value D) (Q.value (fun i => Empty × D i)) (Q.mono D _) (Q.add D Empty)
      rw [hzero]
      exact le_trans (by simpa using he : Q.value D 0 ≤ 0) (exp_pos _).le
    have hb := bound j
    rw [hn.value D _ hzero, ← mul_div_assoc, div_le_iff₀ h2, mul_comm t,
      ← le_div_iff₀ ht] at hb
    exact (le_trans (le_of_eq (exp_log (lt_of_lt_of_le zero_lt_one
      (ordinary_one_le _ hzero (Q.value D) (Q.value (fun _ => Unit))
        (Q.mono _ D) Q.unit))).symm) (exp_le_exp.mpr hb))
  have hsum := spectral_sum_le V (Q.value D) (Q.value (fun i => J × D i))
    (Q.mono D _) (Q.add D J)
  have hv : 0 < Q.value D (∑ j, V j) := zero_lt_one.trans_le
    (ordinary_one_le _ hz (Q.value D) (Q.value (fun _ => Unit)) (Q.mono _ D) Q.unit)
  have hup : Q.value D (∑ j, V j) ≤ (Fintype.card J : ℝ) * exp (M * log 2 / t) :=
    hsum.trans (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterm j))
  calc
    _ ≤ t * (log ((Fintype.card J : ℝ) * exp (M * log 2 / t)) / log 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (log_le_log hv hup) h2.le) ht.le
    _ = M + t * (log (Fintype.card J) / log 2) := by
      rw [log_mul (zero_lt_one.trans_le hJ).ne' (exp_pos _).ne',log_exp]
      field_simp
      <;> ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right htl hj)
end Q484.Unnumbered20
