import Q484.JointCrystal.ManyFullWindow
import Q484.JointCrystal.ManyRationalRead
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Criterion
open Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : Type} [Field K] [NumberField K]
  {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [Normal K Ω]
  {E : Option ι → WeierstrassCurve.Affine K} {betti : ∀ i, CurveBetti (E i) Ω}
  {L : Type} [Field L] [CharZero L] {B : ι → Frame L} {A : Frame ℂ} {U : ι → Frame ℂ}

def ManyRationalWindowInput (betti : ∀ i, CurveBetti (E i) Ω)
    (B : ι → Frame L) (A : Frame ℂ) (U : ι → Frame ℂ) (hf : A.det ≠ 0) : Prop :=
  ∀ (f : MvPolynomial (Empty ⊕ Slots ι) ℚ) (anchor : ι → Fin 5 → ℕ),
    manyAnchorValue f anchor ≠ 0 →
    let m := Classical.choose (many_rational_readout f)
    let c := Classical.choose (Classical.choose_spec (many_rational_readout f) m le_rfl)
    let e := Classical.choose (manySelect_entry m A U hf)
    let Φ := (Q484.Readout.rationalFunctional ℂ c).toContinuousLinearMap
    let d := Fintype.card (Words ι m)
    let x := pairColumn m A U
    let G := symmetryForms (Q484.CrystalFull.Letter ι) (2*m)
    ∃ (k l b : ℕ), 0 < k ∧ l.Prime ∧ 0 < b ∧
      ∀ (j q : ℕ → ℕ) (P : ℕ → Finset ℕ) [∀ r, ∀ t : ↥(P r), Fact t.val.Prime],
        (∀ᶠ r in atTop, DenseSelectedAt e x G k l b d r (j r) (q r) (P r)) →
        (∀ᶠ r in atTop, P r = primeWindowSet (window b r (j r))) →
        Nonempty (ManyNodeModels betti e x G k b d j q P) ∧
        ∃ a : ℕ, ∀ᶠ r in atTop,
          let F := stageSystem x G d (level b d) (cutoff b) r (j r)
          let N := Q484.Main.sampledIndex F (P r) (q r)
          ∃ y : ManyNode ι (N^a), manyNodeNat y = anchor ∧
            Nonempty (Arithmetic (equationSpace ℂ F) Φ (manyPhysicalJet m A (manyGridValue f) y) N
              (manyReceivingJet m B y (MvPolynomial.aeval (manyEntries Empty.elim B) f)
                (manyGridValueOver L f y) = Q484.Readout.pureCoordinates (2*m) (manyDirection ι L)))

theorem ManyRationalWindowInput.full {hf : A.det ≠ 0}
    (data : ManyRationalWindowInput betti B A U hf) : ManyFullWindowInput betti B A U := by
  intro f anchor ha
  let m := Classical.choose (many_rational_readout f)
  let c := Classical.choose (Classical.choose_spec (many_rational_readout f) m le_rfl)
  let e := Classical.choose (manySelect_entry m A U hf)
  let Φ := (Q484.Readout.rationalFunctional ℂ c).toContinuousLinearMap
  refine ⟨m,e,Φ,Classical.choose_spec (manySelect_entry m A U hf),?_,data f anchor ha⟩
  intro D i
  exact manyGridValue_readout f (Q484.Readout.rationalFunctional ℂ c)
    (Classical.choose_spec (Classical.choose_spec (many_rational_readout f) m le_rfl)) A hf i

end Q484.JointCrystal
