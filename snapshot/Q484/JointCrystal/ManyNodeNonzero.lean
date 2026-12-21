import Q484.JointCrystal.ManyEventualWindow
import Q484.JointCrystal.ManyNodeMove

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Criterion
open Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem ManyNodeModels.nonzero {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {e : (Words ι m)} {A : Frame ℂ} {U : ι → Frame ℂ} {k p b d : ℕ}
    {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} [inst : ∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e (pairColumn m A U) (symmetryForms (Q484.CrystalFull.Letter ι) (2*m)) k p b d r (j r) (q r) (P r))
    (hd : d = Fintype.card (Words ι m))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ᶠ r in atTop, let y := window b r (j r); P r ⊆ primeWindowSet y ∧
      δ * ((primeWindowSet y).card : ℝ) ≤ ((P r).card : ℝ))
    (hb : 0 < b)
    {K : Type} [Field K] [NumberField K]
    {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [Normal K Ω]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    (C : ManyNodeModels betti e (pairColumn m A U) (symmetryForms (Q484.CrystalFull.Letter ι) (2*m)) k b d j q P)
    (hg : ∀ᶠ l in cofinite, GoodPlace betti l)
    (hf : A.det ≠ 0) (he : ∀ i, A.det = (U i).det)
    {L : Type} [Field L] [CharZero L] (B : ι → Frame L) (hb' : ∀ i, (B i).det = 1)
    (f : MvPolynomial (Empty ⊕ Slots ι) ℚ) (anchor : ι → Fin 5 → ℕ)
    (ha : manyAnchorValue f anchor ≠ 0)
    (Φ : (Words ι m → ℂ) →L[ℂ] ℂ)
    (read : ∀ {D : ℕ} (i : ManyNode ι D), Φ (manyGridVector m A i) = A.det ^ m * manyGridValue f i)
    (a : ℕ)
    (arithmetic : ∀ᶠ r in atTop,
      let F := stageSystem (pairColumn m A U) (symmetryForms (Q484.CrystalFull.Letter ι) (2*m)) d
        (level b d) (cutoff b) r (j r)
      let N := Q484.Main.sampledIndex F (P r) (q r)
      ∃ y : ManyNode ι (N^a), manyNodeNat y = anchor ∧
        Nonempty (Arithmetic (equationSpace ℂ F) Φ (manyPhysicalJet m A (manyGridValue f) y) N
          (manyReceivingJet m B y (MvPolynomial.aeval (manyEntries Empty.elim B) f)
            (manyGridValueOver L f y) = Q484.Readout.pureCoordinates (2*m) (manyDirection ι L)))) :
    MvPolynomial.aeval (manyEntries Empty.elim B) f ≠ 0 := by
  let F := fun r => stageSystem (pairColumn m A U) (symmetryForms (Q484.CrystalFull.Letter ι) (2*m)) d
    (level b d) (cutoff b) r (j r)
  let N := fun r => Q484.Main.sampledIndex (F r) (P r) (q r)
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [sel,eventually_ge_atTop 1] with r hs hr
    have hcount : r ≤ Q484.Scales.count b r (j r) := by
      simpa [Q484.Scales.count] using Nat.pow_le_pow_right hr
        (show 1 ≤ step b (j r) from step_pos hb _)
    exact hcount.trans ((dense_count_le_stage hb hr hs.stage).trans
      (selected_index_close hb hr hs).1)
  have move := ManyNodeModels.move sel hd hδ hδ1 hp hb betti C hg hf he a
  have endpt := hN.eventually (manyEventualWindow f A hf B hb' anchor ha Φ read a)
  obtain ⟨r,⟨y,hy,⟨input⟩⟩,approx,last⟩ := (arithmetic.and (move.and endpt)).exists
  exact last y hy _ approx input

end Q484.JointCrystal

