import Q484.JointCrystal.ManyNodeSampleDiagonal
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

noncomputable def manyNodeSampleGeometry (x : Grid → V → F)
    {c q : ℕ} {R A B H : ℝ} (fw : complexBallApproximation F)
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
    (b : FinitePlace F → ℝ) (hb : ∀ v, 0 ≤ b v)
    (cost : ∀ s, coefficientCost s b (fun _ => 0) ≤ B)
    (receive : ∀ (v : ↥recv) y, accept v y → ∀ i, v.val (x y i) ≤ Real.exp (b v.val))
    (away : ∀ v ∉ recv, ∀ y, curveBoxChartKeep idx (bad v) y → ∀ i, v (x y i) ≤ Real.exp (b v)) :
    ChainShiftJetGeometry c R A B H x := by
  let good := fun (v : FinitePlace F) (y : Grid) =>
    if hv : v ∈ recv then accept ⟨v,hv⟩ y else curveBoxChartKeep idx (bad v) y
  have card : Fintype.card Vec = N^2 := by simp [Fintype.card_fun,ZMod.card]
  refine {
    J := Blk, A := Vec, P := P, fw := fw, hsz := hsz, N := N, g := 1, C := 1,
    hN := NeZero.pos _, hg := by decide, hA := card, embed := curveSampleEmbed idx,
    loci := manySampleDiagonal Vec, hbad := ?_, recv := recv, q := q, hq := hq, hc := hc,
    hcg := by simpa using hcg, hi := by simpa using hi, hp := hp, ht := ht,
    accept := accept, arch := arch, good := fun _ => good, ha := ha, hw := hw, other := ?_,
    row := row, archBound := archBound, finBound := ?_ }
  · intro K _ i
    simpa [manySampleDiagonal,card] using (card_image_le (s:=(univ : Finset Vec)) (f:=fun a => fun _ : ↥K => a))
  · intro incidence f hf _
    constructor
    · intro v y hy
      simpa [good,v.property] using hy
    · intro v hv y
      simp only [good,dif_neg hv]
      exact manySampleDiagonal_bad idx f (manySampleDiagonal_inj f hf) (bad v) (cut v hv) y
  · intro incidence f hf _
    refine ⟨b,hb,cost,?_⟩
    intro v y hy
    by_cases hv : v ∈ recv
    · exact receive ⟨v,hv⟩ y (by simpa [good,hv] using hy)
    · exact away v hv y (by simpa [good,hv] using hy)

#print axioms manyNodeSampleGeometry
end Q484.JointCrystal
