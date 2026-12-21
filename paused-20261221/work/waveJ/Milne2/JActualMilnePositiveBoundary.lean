import JActualMilneBoundaryLoss
namespace Q484.Spectral
open Real Filter Topology

def milneBoundaryPositive : Prop :=
  ∀ (S W : Finset (ℝ × ℝ)), S.Nonempty → (∀ v ∈ W, v ≠ 0) →
    ∀ (N h : ℕ → ℕ) (rate M flux : ℕ → ℝ) (C : ℝ),
    StrictMono N → Tendsto N atTop atTop → Tendsto rate atTop atTop →
    Tendsto (fun R => (log (2 + (h R : ℝ)) / log 2) / N R) atTop (𝓝 0) →
    (∀ R, boundary25Sample S W (N R) (h R) (rate R) (M R) C (flux R)) → (∀ R, M R < flux R) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, flux R ≤ M R + ε * N R

theorem milneBoundaryOfPositive (b : milneBoundaryPositive) : milneBoundaryEpsilon := by
  intro S W hs hw N h rate M flux C mono hn hr he ev ε hε
  by_contra hbad
  have hf : ∃ᶠ R in atTop, M R + ε * (N R : ℝ) < flux R := by
    simpa only [Filter.Frequently, not_lt] using hbad
  have step : ∀ k : ℕ, ∃ R : ℕ, k ≤ R ∧ M R + ε * (N R : ℝ) < flux R ∧
      boundary25Sample S W (N R) (h R) (rate R) (M R) C (flux R) := by
    intro k
    obtain ⟨R,⟨hlt,hsample⟩,hk⟩ :=
      ((hf.and_eventually ev).and_eventually (eventually_ge_atTop k)).exists
    exact ⟨R,hk,hlt,hsample⟩
  choose nextIndex hnext using step
  let φ : ℕ → ℕ := Nat.rec (nextIndex 0) (fun _ prev => nextIndex (prev + 1))
  have hφ : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact (hnext (φ n + 1)).1
  have hsub : ∀ n, M (φ n) + ε * (N (φ n) : ℝ) < flux (φ n) ∧
      boundary25Sample S W (N (φ n)) (h (φ n)) (rate (φ n)) (M (φ n)) C (flux (φ n)) := by
    intro n
    cases n with
    | zero => exact (hnext 0).2
    | succ n => exact (hnext (φ n + 1)).2
  have htop := hφ.tendsto_atTop
  have hlt : ∀ n, M (φ n) < flux (φ n) := by
    intro n
    have hn' : 0 ≤ ε * (N (φ n) : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg _)
    exact lt_of_le_of_lt (le_add_of_nonneg_right hn') (hsub n).1
  have hest := b S W hs hw (N ∘ φ) (h ∘ φ) (rate ∘ φ) (M ∘ φ) (flux ∘ φ) C
    (mono.comp hφ) (hn.comp htop) (hr.comp htop) (he.comp htop)
    (fun n => (hsub n).2) hlt ε hε
  obtain ⟨n,hgood⟩ := hest.exists
  exact (not_le_of_gt (hsub n).1) hgood

end Q484.Spectral
