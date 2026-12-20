import Q484.JointCrystal.ManyRationalWindow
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

def ManyEvenWindowInput (betti : ∀ i, CurveBetti (E i) Ω)
    (B : ι → Frame L) (A : Frame ℂ) (U : ι → Frame ℂ) (hf : A.det ≠ 0) : Prop :=
  ∀ (f : MvPolynomial (Empty ⊕ Slots ι) ℚ) (anchor : ι → Fin 5 → ℕ),
    manyAnchorValue f anchor ≠ 0 →
    let m := Classical.choose (many_rational_readout f) + 1
    let c := Classical.choose (Classical.choose_spec (many_rational_readout f) m (Nat.le_succ _))
    let e := Classical.choose (manySelect_entry m A U hf)
    let Φ := (Q484.Readout.rationalFunctional ℂ c).toContinuousLinearMap
    let d := Fintype.card (Words ι m)
    let x := pairColumn m A U
    let G := symmetryForms (Q484.CrystalFull.Letter ι) (2*m)
    ∃ (l b : ℕ), l.Prime ∧ 0 < b ∧
      ∀ (j q : ℕ → ℕ) (P : ℕ → Finset ℕ) [∀ r, ∀ t : ↥(P r), Fact t.val.Prime],
        (∀ᶠ r in atTop, DenseSelectedAt e x G (2*m) l b d r (j r) (q r) (P r)) →
        (∀ᶠ r in atTop, P r = primeWindowSet (window b r (j r))) →
        Nonempty (ManyNodeModels betti e x G (2*m) b d j q P) ∧
        ∃ a : ℕ, ∀ᶠ r in atTop,
          let F := stageSystem x G d (level b d) (cutoff b) r (j r)
          let N := Q484.Main.sampledIndex F (P r) (q r)
          ∃ y : ManyNode ι (N^a), manyNodeNat y = anchor ∧
            Nonempty (Arithmetic (equationSpace ℂ F) Φ (manyPhysicalJet m A (manyGridValue f) y) N
              (manyReceivingJet m B y (MvPolynomial.aeval (manyEntries Empty.elim B) f)
                (manyGridValueOver L f y) = Q484.Readout.pureCoordinates (2*m) (manyDirection ι L)))

theorem ManyEvenWindowInput.full {hf : A.det ≠ 0}
    (data : ManyEvenWindowInput betti B A U hf) : ManyFullWindowInput betti B A U := by
  intro f anchor ha
  let m := Classical.choose (many_rational_readout f) + 1
  let c := Classical.choose (Classical.choose_spec (many_rational_readout f) m (Nat.le_succ _))
  let e := Classical.choose (manySelect_entry m A U hf)
  let Φ := (Q484.Readout.rationalFunctional ℂ c).toContinuousLinearMap
  obtain ⟨l,b,hl,hb,rows⟩ := data f anchor ha
  have hk : 0 < 2*m := Nat.mul_pos (by decide) (Nat.succ_pos _)
  refine ⟨m,e,Φ,Classical.choose_spec (manySelect_entry m A U hf),?_,2*m,l,b,hk,hl,hb,rows⟩
  intro D i
  exact manyGridValue_readout f (Q484.Readout.rationalFunctional ℂ c)
    (Classical.choose_spec (Classical.choose_spec (many_rational_readout f) m (Nat.le_succ _))) A hf i

theorem manyEvenSelected {σ : Type} [Fintype σ] [DecidableEq σ] (h : ℕ) (hh : 0 < h) (e : Words σ h) (F : Frame ℂ) (U : σ → Frame ℂ)
    (ne : pairColumn h F U e ≠ 0) {l b : ℕ} (hl : l.Prime) (hb : 0 < b) :
    let d := Fintype.card (Words σ h)
    let initial := symmetryForms (Q484.CrystalFull.Letter σ) (2*h)
    ∃ (j q : ℕ → ℕ) (P : ℕ → Finset ℕ),
      Tendsto (fun r => Q484.Main.stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop ∧
      (∀ᶠ r in atTop, DenseSelectedAt e (pairColumn h F U) initial (2*h) l b d r (j r) (q r) (P r)) ∧
      (∀ r, P r = primeWindowSet (window b r (j r))) ∧
      (∀ r, ∀ t : ↥(P r), Fact t.val.Prime) := by
  exact manySelect_full_ne h e F U ne (Nat.mul_pos (by decide : 0 < 2) hh) hl hb

#print axioms manyEvenSelected
#print axioms ManyEvenWindowInput.full
end Q484.JointCrystal
