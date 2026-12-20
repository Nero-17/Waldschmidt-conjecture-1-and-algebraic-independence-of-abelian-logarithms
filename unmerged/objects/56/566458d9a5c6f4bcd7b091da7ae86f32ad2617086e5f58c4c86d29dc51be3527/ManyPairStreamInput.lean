import Q484.JointCrystal.ManyStreamEven
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Criterion
open Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter
open Q484.SingleCrystal NumberField Q484.Smooth Q484.Tensor Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : Type} [Field K] [NumberField K]
  {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [Normal K Ω]
  {E : Option ι → WeierstrassCurve.Affine K} {betti : ∀ i, CurveBetti (E i) Ω}
  {L : Type} [Field L] [CharZero L] {B : ι → Frame L} {A : Frame ℂ} {U : ι → Frame ℂ}
  {Base : Type} [Field Base] [NumberField Base]
  {prime : ℕ} [Fact prime.Prime] {place : Ideal (𝓞 Base)} [place.IsMaximal]
  [place.LiesOver (Ideal.span {(prime : ℤ)})]

def ManyPairStreamInput (prime : ℕ) [Fact prime.Prime]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (betti : ∀ i, CurveBetti (E i) Ω)
    (B : ι → Frame L) (A : Frame ℂ) (U : ι → Frame ℂ) (hf : A.det ≠ 0) : Prop :=
  ∀ (f : MvPolynomial (Empty ⊕ Slots ι) ℚ) (anchor : ι → Fin 5 → ℕ),
    manyAnchorValue f anchor ≠ 0 →
    let m := Classical.choose (many_rational_readout f) + 1
    let c := Classical.choose (Classical.choose_spec (many_rational_readout f) m (Nat.le_succ _))
    let e := Classical.choose (manySelect_entry m A U hf)
    let Φ := (Q484.Readout.rationalFunctional ℂ c).toContinuousLinearMap
    let d := Fintype.card (Q484.CrystalFull.Letter ι)
    let b := 100*(d^(2*m))*(2*m)
    let x := pairColumn m A U
    let G := symmetryForms (Q484.CrystalFull.Letter ι) (2*m)
    ∃ l : ℕ, l.Prime ∧
      ∀ (j q : ℕ → ℕ) (P : ℕ → Finset ℕ) [∀ r, ∀ t : ↥(P r), Fact t.val.Prime],
        (∀ᶠ r in atTop, DenseSelectedAt e x G (2*m) l b (d^(2*m)) r (j r) (q r) (P r)) →
        (∀ᶠ r in atTop, P r = primeWindowSet (window b r (j r))) →
        ManyStreamModels betti e x G (2*m) b (d^(2*m)) j q P ∧
        let F := fun r => stageSystem x G (d^(2*m)) (level b (d^(2*m))) (cutoff b) r (j r)
        let N := fun r => Q484.Main.sampledIndex (F r) (P r) (q r)
        ∃ (a power ef ep en nv cap : ℕ) (α β C D₀ cost : ℝ),
          0 < a ∧ 0 < power ∧ 0 < α ∧ 0 < β ∧ 0 ≤ C ∧ β+C+3 < D₀ ∧
          ∀ᶠ r in atTop,
            ∀ h : ∀ i t, anchor i t < (N r)^a + 1,
              let y : ManyNode ι ((N r)^a) := fun i t => ⟨anchor i t,h i t⟩
              ManyDyadicAt prime place power ef ep en nv cap β C D₀ cost
                (upperQ α (N r) (degree b r (j r))) (N r) (equationSpace ℂ (F r)) Φ
                (manyPhysicalJet m A (manyGridValue f) y)
                (manyReceivingJet m B y (MvPolynomial.aeval (manyEntries Empty.elim B) f)
                  (manyGridValueOver L f y) = Q484.Readout.pureCoordinates (2*m) (manyDirection ι L))

theorem manyPairWords_card (ι : Type) [Fintype ι] (m : ℕ) :
    Fintype.card (Words ι m) = Fintype.card (Q484.CrystalFull.Letter ι) ^ (2*m) := by
  unfold Words
  rw [Fintype.card_fun, Fintype.card_fin]

theorem ManyPairStreamInput.even {hf : A.det ≠ 0}
    (data : ManyPairStreamInput prime place betti B A U hf) :
    ManyStreamEvenInput prime place betti B A U hf := by
  intro f anchor ha m c e Φ
  let d := Fintype.card (Q484.CrystalFull.Letter ι)
  have hd : 0 < d := Fintype.card_pos_iff.mpr ⟨(none,0,0)⟩
  obtain ⟨l,hl,rows⟩ := data f anchor ha
  rw [manyPairWords_card ι m]
  exact ⟨l,100*(d^(2*m))*(2*m),hl,
    Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hd _)) (Nat.mul_pos (by decide) (Nat.succ_pos _)),rows⟩

theorem ManyPairStreamInput.full {hf : A.det ≠ 0}
    (data : ManyPairStreamInput prime place betti B A U hf)
    (hg : ∀ᶠ l in cofinite, GoodPlace betti l)
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ) :
    ManyReductionFullInput betti B A U :=
  data.even.full hg planes

#print axioms manyPairWords_card
#print axioms ManyPairStreamInput.full
end Q484.JointCrystal
