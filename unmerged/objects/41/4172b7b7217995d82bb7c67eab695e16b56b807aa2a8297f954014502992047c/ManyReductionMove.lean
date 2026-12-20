import Q484.JointCrystal.ManyNodeMove
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General
open Q484.Crystal Q484.Scales Q484.Stopping Q484.Upper Filter Finset
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def ManyReductionWindows {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {K : Type} [Field K] [NumberField K]
    {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [Normal K Ω]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    (x : Words ι m → ℂ) (initial : Set (Words ι m → ℤ)) (b d : ℕ) (j : ℕ → ℕ) : Prop :=
  ∀ tests : Finset (Fin 5 → ℤ), ∀ᶠ r in atTop,
    Nonempty (ReductionWindow betti (GoodPlace betti) m
      (equationSpace ℂ (stageSystem x initial d (level b d) (cutoff b) r (j r))) tests)

theorem ManyReductionWindows.move {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {e : (Words ι m)} {A : Frame ℂ} {U : ι → Frame ℂ} {k p b d : ℕ}
    {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} [inst : ∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e (pairColumn m A U) (symmetryForms (Letter ι) (2*m)) k p b d r (j r) (q r) (P r))
    (hb : 0 < b)
    {K : Type} [Field K] [NumberField K]
    {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [Normal K Ω]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    (C : ManyReductionWindows betti (pairColumn m A U) (symmetryForms (Letter ι) (2*m)) b d j)
    (hf : A.det ≠ 0) (he : ∀ i, A.det = (U i).det)
    (a : ℕ) :
    let F := fun r => stageSystem (pairColumn m A U) (symmetryForms (Letter ι) (2*m)) d (level b d) (cutoff b) r (j r)
    let N := fun r => Q484.Main.sampledIndex (F r) (P r) (q r)
    let W := fun r => equationSpace ℂ (F r)
    ∀ᶠ r in atTop, ∀ y : ManyNode ι ((N r)^a), ∃ z ∈ W r,
      ‖manyGridVector m A y - z‖ ≤ ((2:ℝ)^(2*(N r)^4))⁻¹ := by
  intro F N W
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [sel,eventually_ge_atTop 1] with r hs hr
    have hcount : r ≤ Q484.Scales.count b r (j r) := by
      simpa [Q484.Scales.count] using Nat.pow_le_pow_right hr
        (show 1 ≤ step b (j r) from step_pos hb _)
    exact hcount.trans ((dense_count_le_stage hb hr hs.stage).trans
      (selected_index_close hb hr hs).1)
  have start := many_stage_start hb sel
  obtain ⟨tests,move⟩ := manyWindowMove betti m A U hf he
  have windows := C tests
  filter_upwards [windows,hN.eventually (move a),start] with r win shift hv
  obtain ⟨w⟩ := win
  obtain ⟨v,hv,err⟩ := hv
  exact shift (W r) w v hv err

#print axioms ManyReductionWindows.move
end Q484.JointCrystal
