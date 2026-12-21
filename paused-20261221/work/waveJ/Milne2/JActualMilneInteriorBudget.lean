import JActualMilnePositiveBoundary
namespace Q484.Spectral
open Real Filter Topology MeasureTheory

theorem milnePositiveBudget {S W : Finset (ℝ × ℝ)} {N h : ℕ} {rate M C flux : ℝ}
    (sample : boundary25Sample S W N h rate M C flux) (hlt : M < flux) :
    0 < C ∧ 0 < N := by
  obtain ⟨I, fi, site, D, fd, A, fa, leg, positive, bits, _, _, hM, _, hflux⟩ := sample
  letI : Fintype I := fi
  letI : ∀ j, Fintype (D j) := fd
  letI : ∀ d, Fintype (A d) := fa
  have hnonneg (j : I) : 0 ≤ log (Fintype.card (D j) : ℝ) / log 2 := by
    have hj : (1 : ℝ) ≤ (Fintype.card (D j) : ℝ) := by
      exact_mod_cast (show 1 ≤ Fintype.card (D j) from positive j)
    exact div_nonneg (Real.log_nonneg hj) (Real.log_nonneg (by norm_num))
  have hp : 0 < C * (N : ℝ) := by
    by_contra! hb
    have hzero (j : I) : log (Fintype.card (D j) : ℝ) / log 2 = 0 := by
      refine le_antisymm ?_ (hnonneg j)
      exact (Finset.single_le_sum (f := fun k => log (Fintype.card (D k) : ℝ) / log 2)
        (fun k _ => hnonneg k) (Finset.mem_univ j)).trans (bits.trans hb)
    have hf : flux = 0 := by simpa [hzero] using hflux
    exact (not_lt_of_ge hM) (hf ▸ hlt)
  constructor
  · exact pos_of_mul_pos_left hp (Nat.cast_nonneg _)
  · by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, mul_zero] at hp
    exact lt_irrefl _ hp

def milneBoundaryInterior : Prop :=
  ∀ (S W : Finset (ℝ × ℝ)), S.Nonempty → (∀ v ∈ W, v ≠ 0) →
    ∀ (N h : ℕ → ℕ) (rate M flux : ℕ → ℝ) (C : ℝ),
    0 < C → (∀ R, 0 < N R) → StrictMono N → Tendsto N atTop atTop → Tendsto rate atTop atTop →
    Tendsto (fun R => (log (2 + (h R : ℝ)) / log 2) / N R) atTop (𝓝 0) →
    (∀ R, boundary25Sample S W (N R) (h R) (rate R) (M R) C (flux R)) → (∀ R, M R < flux R) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, flux R ≤ M R + ε * N R

theorem milneBoundaryOfInterior (h : milneBoundaryInterior) : milneBoundaryPositive := by
  intro S W hs hw N H rate M flux C mono hn hr he ev hlt
  have hp := fun R => milnePositiveBudget (ev R) (hlt R)
  exact h S W hs hw N H rate M flux C (hp 0).1 (fun R => (hp R).2)
    mono hn hr he ev hlt

end Q484.Spectral
