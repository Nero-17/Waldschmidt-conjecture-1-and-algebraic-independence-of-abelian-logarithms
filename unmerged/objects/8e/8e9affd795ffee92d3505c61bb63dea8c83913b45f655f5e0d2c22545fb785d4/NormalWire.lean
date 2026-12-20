import Q484.Spectral.WireLaw
import Q484.Spectral.ImageTarget
namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Real
open scoped Classical

/-- Move only the second endpoint from a collapsed pair. The bound works
for a general nonzero two-leg tensor, including the shared-index tensor. -/
theorem normal_pair_bound {S : Type} [Fintype S] {p : S → ℝ × ℝ}
    {targets : Set ImageTarget} (ord : ∀ T ∈ targets, T.ordinary)
    {f : ProbeImage} (hf : targetImages targets f)
    {Q : OrdinarySystem S} {t : ℝ} (normal : ProbeNormal f.cost p Q t)
    (q : Bool → S) (D : Type) [Fintype D] (V : (Bool → D) → ℂ) (hv : V ≠ 0) :
    t * (log (Q.placed q (fun _ => D) V) / log 2) ≤
      cartesianLength (p (q false)) (p (q true)) * (log (Fintype.card D) / log 2) := by
  have move := f.move Bool (fun _ => p (q false)) (fun i => p (q i)) (fun _ => D) V hv
  have collapse : f.cost Bool (fun _ => p (q false)) (fun _ => D) V = 0 := by
    obtain ⟨T,hT,a,g,hg⟩ := hf
    rw [hg.value]
    change a * T.cost Bool (fun _ => g (p (q false))) (fun _ => D) V = 0
    rw [(ord T hT).collapse _ _ _ V hv, mul_zero]
  rw [collapse, zero_add, normal.placed q _ V hv] at move
  simpa [Fintype.sum_bool, cartesianLength] using move

theorem normal_wire_bound {S : Type} [Fintype S] {p : S → ℝ × ℝ}
    {targets : Set ImageTarget} (ord : ∀ T ∈ targets, T.ordinary)
    {f : ProbeImage} (hf : targetImages targets f)
    {Q : OrdinarySystem S} {t : ℝ} (normal : ProbeNormal f.cost p Q t)
    (ht : 0 < t) (q : Bool → S) (D : Type) [Fintype D]
    (L : ℝ) (hl : cartesianLength (p (q false)) (p (q true)) ≤ L)
    (c : ℝ) (hc : (Fintype.card D : ℝ) ≤ exp c) :
    Q.placed q (fun _ => D) (fun y => wireEnd (y false) (y true)) ∈ Set.Icc 0
      (exp (L * c / t)) := by
  refine ⟨Q.placedNonneg _ _ _, ?_⟩
  by_cases hd : 0 < Fintype.card D
  · let x : D := Classical.choice (Fintype.card_pos_iff.mp hd)
    have hv : (fun y : Bool → D => wireEnd (y false) (y true)) ≠ 0 := by
      intro h
      have hy := congrFun h (fun _ => x)
      simp [wireEnd] at hy
    have bound := normal_pair_bound ord hf normal q D _ hv
    have h2 : 0 < log 2 := log_pos (by norm_num)
    have raw := mul_le_mul_of_nonneg_right bound h2.le
    simp only [mul_assoc, div_mul_cancel₀ _ h2.ne'] at raw
    have hcard := log_le_log (by exact_mod_cast hd : (0 : ℝ) < Fintype.card D) hc
    rw [log_exp] at hcard
    have hc0 := (log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card D from hd))).trans hcard
    by_cases hpos : 0 < Q.placed q (fun _ => D) (fun y => wireEnd (y false) (y true))
    · rw [← log_le_log_iff hpos (exp_pos _), log_exp, le_div_iff₀ ht, mul_comm _ t]
      exact raw.trans ((mul_le_mul_of_nonneg_left hcard (sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hl hc0))
    exact (le_of_not_gt hpos).trans (exp_pos _).le
  · haveI : IsEmpty D := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hd)
    have hz : incidenceTensor q (fun _ => D) (fun y => wireEnd (y false) (y true)) = 0 := by
      funext x
      exact isEmptyElim (((incidenceEquiv q (fun _ => D)).symm x) false)
    unfold OrdinarySystem.placed
    rw [hz, Q.zero]
    exact (exp_pos _).le

#print axioms normal_wire_bound
end Q484.Unnumbered20
