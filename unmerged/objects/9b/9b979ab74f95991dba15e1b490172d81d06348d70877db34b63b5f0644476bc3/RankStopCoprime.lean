import Q484.Main.SelectedSequence
import Q484.SignedFull.ScaledPool
namespace Q484.Height
open Q484.Main Q484.Signed Q484.Scales Filter

theorem rankStopCoprime {κ : Type} [Fintype κ] [DecidableEq κ] {base : κ} {h : κ → ℂ}
    {b n₀ p k₁ : ℕ} {N seq j q : ℕ → ℕ} {forms : ℕ → Set (κ → ℤ)}
    (hb : 0 < b) (hn : 0 < n₀) (growth : Tendsto N atTop atTop)
    (sample : ∀ᶠ t in atTop, seq t = sampledIndex (forms t) (scaledPool b j t) (q t) ∧
      ConditionedAt base h (forms t) (scaledPool b j t) p k₁ (N t) (q t)) :
    ∀ᶠ t in atTop, Nat.Coprime n₀ (seq t ^ k₁) := by
  filter_upwards [sample,growth.eventually (eventually_gt_atTop n₀),eventually_gt_atTop n₀]
    with t hs hg ht
  have lower (l : ℕ) (hl : l ∈ scaledPool b j t) : n₀ < l := by
    have hwin : t ≤ window b t (j t) := by
      unfold window
      have he := step_pos hb (j t)
      exact Nat.le_self_pow (by positivity) _
    exact (ht.trans_le hwin).trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hl).1).1
  have hq : n₀ < q t := by
    by_cases hem : (scaledPool b j t).Nonempty
    · obtain ⟨l,hl⟩ := hem
      exact (lower l hl).trans (hs.2.2.2.1 l hl)
    · have hm := hs.2.2.2.2.1
      rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hm
      exact hg.trans_le (by simpa [sampledIndex] using hm)
  have cop (l : ℕ) (hl : l.Prime) (lt : n₀ < l) : Nat.Coprime n₀ l :=
    (hl.coprime_iff_not_dvd.mpr fun hd => lt.not_ge (Nat.le_of_dvd hn hd)).symm
  rw [hs.1, sampledIndex]
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.mul_right (cop _ hs.2.1 hq)
  apply Nat.Coprime.pow_right
  exact Nat.coprime_prod_right_iff.mpr fun l hl =>
    cop l (Finset.mem_filter.mp hl).2 (lower l hl)

#print axioms rankStopCoprime
end Q484.Height
