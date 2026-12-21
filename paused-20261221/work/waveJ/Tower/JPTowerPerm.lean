import JMTowerPerm
import Q484.Local.WaveShear

namespace Q484.Local

variable {I D F W : Type} [Field F] [DecidableEq D] {t c : ℕ}

theorem towerWaveShearCorrection (e : I ≃ Fin t × D) (p : Equiv.Perm I)
    (V : Matrix (Fin c) (Fin t) F) :
    waveShear p (reindexedCorrection e V) =
      reindexedCorrection (p.trans e) V := by
  unfold waveShear
  exact towerCorrectionRelabel e p V

theorem towerWaveShearMaskedBudget [Fintype I] [DecidableEq I] [Fintype D]
    (e : W → I ≃ Fin t × D) (p : W → Equiv.Perm I)
    (V : Matrix (Fin c) (Fin t) F) {r : ℝ} (hr : 8 ≤ r) (s : ℕ)
    (budget : ((c * Fintype.card D : ℕ) : ℝ) * r^31 ≤
      (Fintype.card I : ℝ) * (2 * (s : ℝ))) :
    ∀ v, ((1 - waveShear (p v) (reindexedCorrection (e v) V)).rank : ℝ) * r^31 ≤
      (Fintype.card I : ℝ) * (2 * (s : ℝ)) := by
  intro v
  rw [towerWaveShearCorrection]
  have h := reindexedCorrection_rank ((p v).trans (e v)) V
  have hr0 : 0 ≤ r := by linarith
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (pow_nonneg hr0 31)).trans budget

#print axioms towerWaveShearMaskedBudget
end Q484.Local
