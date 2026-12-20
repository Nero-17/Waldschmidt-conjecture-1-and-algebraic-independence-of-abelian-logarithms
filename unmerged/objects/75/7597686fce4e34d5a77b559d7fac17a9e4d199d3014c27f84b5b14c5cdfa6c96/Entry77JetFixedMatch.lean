import Q484.Katz.Entry77JetTargetSeries

namespace Q484.Katz
open Q484.Height.MarkedProjection
set_option maxHeartbeats 1600000

theorem entry77JetFixedMatch {L F K : Type} [Field L] [Field F] [NormedField K] [CharZero K]
    [Algebra L F] {d : ℕ} (σ : F →+* K) (v v' : Values (F:=F) Entry77Labels)
    (g₂ g₂' : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L)
    (Bp : Matrix (Fin 2) (Fin 2) K)
    (hx : σ v.X = σ v'.X)
    (hw : ∀ i, σ (v.W (none,i)) = σ (v'.W (none,i)))
    (hw' : ∀ i, σ (v.W' (none,i)) = σ (v'.W' (none,i)))
    (hb : ∀ i, σ (v.B (none,i)) = σ (v'.B (none,i)))
    (hg : ∀ i, g₂ (none,i) = g₂' (none,i)) :
    entry77FixedPoint (entry77JetSeries σ v g₂ a) =
      entry77FixedPoint (entry77JetTargetSeries σ v' g₂' a Bp) := by
  rw [entry77JetTarget_fixed]
  funext j
  rcases j with _|(_|⟨i,r⟩)
  · rfl
  · change MvPowerSeries.C (σ v.X) + (∑ j, MvPowerSeries.C (σ (algebraMap L F (a j).scalar)) *
        MvPowerSeries.X j) = MvPowerSeries.C (σ v'.X) + (∑ j,
        MvPowerSeries.C (σ (algebraMap L F (a j).scalar)) * MvPowerSeries.X j)
    rw [hx]
  · change entry77JetAxes σ v g₂ a (none,i) (entry77JetOrder r) =
      entry77JetAxes σ v' g₂' a (none,i) (entry77JetOrder r)
    unfold entry77JetAxes
    rw [hw i,hw' i,hb i,hg i]
#print axioms entry77JetFixedMatch
end Q484.Katz
