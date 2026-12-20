import Q484.JointCrystal.ManyNodeNonzero
import Q484.JointCrystal.ManyPairRawMode
open Filter Q484.Division
open Q484.PositiveSection Q484.ChartPhysical Q484.Scales Q484.CompareFull Q484.MovingCompare Q484.QuantTheta
namespace Q484.JointCrystal
open Q484.Height.ComplexFactor
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open Q484.General Q484.Stopping Q484.Corners Q484.Upper Q484.Quant Q484.Mixed Q484.Smooth Q484.Arch
open scoped Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
theorem entry74Real19 {S : Type} [Fintype S] [DecidableEq S] {n d : ℕ}
    (dPhys b₀ : ℕ) (hdPhys : max (2*n+75) (b₀+3) ≤ dPhys)
    (h : Fin d ≃ Q484.CrystalFull.Letter S)
    (u₀ : Q484.CrystalFull.Frame ℂ) (v₀ : S → Q484.CrystalFull.Frame ℂ)
    (hu : u₀.det ≠ 0) (hv : ∀ i, (v₀ i).det ≠ 0)
    {L : Type} [Field L] [NumberField L]
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (periods : Option S × Fin 2 → FW.Periods)
    (fw : ∀ i, FW.OneVariable (periods i) {0}) (hadd : ∀ i, FW.Addition (periods i) (E i) i {0})
    (Λ η : Option S × Fin 2 → ℤ × ℤ →+ ℂ)
    (hΛ : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I : ℂ) * (i.1.elim u₀ v₀)⁻¹ 0 r =
      Λ i (if r = 0 then (1,0) else (0,1)))
    (hη : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I : ℂ) * (i.1.elim u₀ v₀)⁻¹ 1 r =
      η i (if r = 0 then (1,0) else (0,1)))
    (sigma : ∀ i, SigmaPeriods (E i).S (Λ i) (η i))
    (period_eq : ∀ i k, Λ i k = FW.period (periods i) k)
    (zeros : ∀ i z, (E i).S z = 0 → ∃ k, z = FW.period (periods i) k)
    (g₂ : Option S × Fin 2 → L) (ii : L)
    (cc p : ℕ) (hn : 1 ≤ n) (hp : 2 ≤ p) (hv₀ : 1 ≤ b₀)
    (T : ℝ) (hT : ⌈T⌉₊ ≤ dPhys+1) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^(2*n))]
    {F : Type} [Field F] [NumberField F] [Algebra L F]
     (τ : F →ₐ[ℚ] ℂ)
    (ζ : F) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod (m^(2*n)))) (hi : τ (algebraMap L F ii) = Complex.I)
    (h₂ :  ∀ i, τ (algebraMap L F (g₂ i)) = (E i).g₂)
    (r₀ : Fin (2*n) × Fin ⌈(Q484.Scales.X m)^3⌉₊),
    let grid := fun y => Q484.FourierCut.gridPoint (torsionEquiv d (m^(2*n)) y)
    ∀
    (ok : (Fin d → ZMod (m^(2*n))) → Prop) (V : (Fin d → ZMod (m^(2*n))) → Values (F:=F) (fun _ : Option S × Fin 2 => Empty)),
    let pt := fun y => point (ok y) (V y)
    (∀ y, ok y → GridManyValues τ.toRingHom (V y) (manyPairForms h u₀ v₀) E (fun j => (grid y j : ℂ))) →
    ManyDyadicGeometry (m := m) (k := 2*n) (manyPairForms h u₀ v₀) E periods (fun _ => {0}) (fun y => ok y.toAdd) p b₀ ((smoothR m^b₀)⁻¹) →
    ManyPairRawLeft (k:=2*n) (m:=m) τ.toRingHom ζ ii
      (fun i => frameManyW g₂ (fun _ j => Empty.elim j) (manyPairUnit h L i))
      (manyBoxBasis h u₀ v₀) (fun y => pt y.toAdd) (dPhys+9) T (1+2*((cc+2:ℕ):ℝ)) := by
  obtain ⟨data⟩ := manyPairModeData h u₀ v₀ E periods Λ η hΛ hη sigma period_eq zeros
  exact manyPairRawMode dPhys b₀ hdPhys h u₀ v₀ hu hv E periods fw hadd data g₂ ii cc p hn hp hv₀ T hT
#print axioms entry74Real19
end Q484.JointCrystal

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Criterion
open Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem ManyNodeModels.nonzeroAtFixedAnchor19 {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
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
    (a : ℕ) (haPos : 0 < a)
    (arithmetic : ∀ᶠ r in atTop,
      let F := stageSystem (pairColumn m A U) (symmetryForms (Q484.CrystalFull.Letter ι) (2*m)) d
        (level b d) (cutoff b) r (j r)
      let N := Q484.Main.sampledIndex F (P r) (q r)
      ∀ y : ManyNode ι (N^a), manyNodeNat y = anchor →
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
  refine ManyNodeModels.nonzero sel hd hδ hδ1 hp hb betti C hg hf he B hb' f anchor ha Φ read a ?_
  have bounds : ∀ᶠ r in atTop, ∀ i t, anchor i t ≤ N r := by
    simp only [Filter.eventually_all]
    exact fun i t => hN.eventually (eventually_ge_atTop (anchor i t))
  filter_upwards [bounds, arithmetic] with r hr ar
  let y : ManyNode ι (N r ^ a) := fun i t =>
    ⟨anchor i t, Nat.lt_succ_of_le ((hr i t).trans (Nat.le_self_pow haPos.ne' _))⟩
  exact ⟨y, rfl, ar y rfl⟩

#print axioms ManyNodeModels.nonzeroAtFixedAnchor19
end Q484.JointCrystal
