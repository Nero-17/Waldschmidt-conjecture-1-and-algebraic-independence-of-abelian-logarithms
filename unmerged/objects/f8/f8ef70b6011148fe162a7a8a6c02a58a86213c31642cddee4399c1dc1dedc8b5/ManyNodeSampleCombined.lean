import Q484.JointCrystal.ManyNodeSampleGeometry
namespace Q484.JointCrystal
open Q484.Local Q484.Crystal Q484.MovingCompare Q484.AddChange Q484.PositiveSection NumberField Finset
open scoped Classical NumberField
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {P I J V F : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    [Fintype I] [DecidableEq I] [Field F] [NumberField F]
    {d N : ℕ} [NeZero N] (idx : Fin d ≃ Col I J)
local notation "Vec" => (Fin 2 → ZMod N)
local notation "Blk" => CurveBoxBlock I
local notation "Grid" => (Fin d → ZMod N)

noncomputable def manyNodeSampleCombined (x : Grid → V → F)
    {c q : ℕ} {R A B₀ B₁ H : ℝ} (fw : complexBallApproximation F)
    (hsz : Fintype.card P = ⌈R^31⌉₊^2)
    (recv : Finset (FinitePlace F)) (hq : 0 < q)
    (hc : c ≤ Fintype.card P) (hcg : Fintype.card Blk ≤ c)
    (hi : 3 * ((Fintype.card P).choose 2 * Fintype.card Blk) < N^2)
    (hp : 3 * (Fintype.card P * Fintype.card P) < Fintype.card (Blk → Vec))
    (ht : 3 * (((recv.card + Fintype.card (InfinitePlace F)) * Fintype.card Grid) *
      (Fintype.card P).choose c) < q^c)
    (accept : ↥recv → Grid → Prop) (arch : InfinitePlace F → Grid → Prop)
    (ha : ∀ v y, (univ.filter fun a => ¬ accept v (y + curveSampleEmbed idx a)).card * q ≤ Fintype.card (Blk → Vec))
    (hw : ∀ v y, (univ.filter fun a => ¬ arch v (y + curveSampleEmbed idx a)).card * q ≤ Fintype.card (Blk → Vec))
    (row : ∀ y, jointEnvelope (fun z => ∃ i, x y i = z) H)
    (archBound : ∀ v y, arch v y → ∀ i, ‖v.embedding (x y i)‖ ≤ Real.exp A)
    (bad : FinitePlace F → Blk → ZMod N → Finset Vec)
    (cut : ∀ v ∉ recv, ∀ r, ∑ b, (bad v b r).card ≤ c)
    (b₀ b₁ : FinitePlace F → ℝ) (hb₀ : ∀ v, 0 ≤ b₀ v) (hb₁ : ∀ v, 0 ≤ b₁ v)
    (cost₀ : ∀ s, coefficientCost s b₀ (fun _ => 0) ≤ B₀)
    (cost₁ : ∀ s, coefficientCost s b₁ (fun _ => 0) ≤ B₁)
    (receive : ∀ (v : ↥recv) y, accept v y → ∀ i, v.val (x y i) ≤ Real.exp (b₀ v.val))
    (away : ∀ v ∉ recv, ∀ y, curveBoxChartKeep idx (bad v) y → ∀ i, v (x y i) ≤ Real.exp (b₁ v)) :
    ChainShiftJetGeometry c R A (B₀+B₁) H x := by
  refine manyNodeSampleGeometry idx x fw hsz recv hq hc hcg hi hp ht accept arch ha hw row archBound
    bad cut (fun v => b₀ v + b₁ v) (fun v => add_nonneg (hb₀ v) (hb₁ v)) ?_ ?_ ?_
  · intro s
    have h := add_le_add (cost₀ s) (cost₁ s)
    simpa [coefficientCost,sum_add_distrib,add_div] using h
  · intro v y hy i
    exact (receive v y hy i).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hb₁ _)))
  · intro v hv y hy i
    exact (away v hv y hy i).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hb₀ _)))
#print axioms manyNodeSampleCombined
end Q484.JointCrystal
