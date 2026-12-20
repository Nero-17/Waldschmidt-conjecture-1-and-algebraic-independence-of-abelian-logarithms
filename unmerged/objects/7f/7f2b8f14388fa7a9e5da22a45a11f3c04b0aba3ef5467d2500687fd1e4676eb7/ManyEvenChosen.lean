import Q484.JointCrystal.ManyEvenDyadic
import Q484.JointCrystal.ManyChosenDyadic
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

def ManyEvenChosenInput (prime : ℕ) [Fact prime.Prime]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (betti : ∀ i, CurveBetti (E i) Ω)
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
        let F := fun r => stageSystem x G d (level b d) (cutoff b) r (j r)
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

theorem ManyEvenChosenInput.dyadic {hf : A.det ≠ 0}
    (data : ManyEvenChosenInput prime place betti B A U hf) :
    ManyEvenDyadicInput prime place betti B A U hf := by
  intro f anchor ha
  obtain ⟨l,b,hl,hb,src⟩ := data f anchor ha
  refine ⟨l,b,hl,hb,?_⟩
  intro j q P inst sel full
  obtain ⟨models,a,power,ef,ep,en,nv,cap,α,β,C,D₀,cost,ha',hp,hα,hβ,hc,hD,rows⟩ :=
    src j q P sel full
  have scale := curveBoxScales hb sel
  refine ⟨models,a,power,ef,ep,en,nv,cap,α,β,C,D₀,cost,_,scale,hp,hα,hβ,hc,hD,?_⟩
  let z : ι × Fin 5 → ℕ := fun u => anchor u.1 u.2
  filter_upwards [rows,scale.m_top.eventually (eventually_gt_atTop (Finset.univ.sup z))]
    with r hr hN
  have bound (i : ι) (t : Fin 5) :=
    Nat.lt_succ_of_lt (((Finset.le_sup (f:=z) (Finset.mem_univ (i,t))).trans_lt hN).trans_le
      (Nat.le_self_pow (Nat.ne_of_gt ha') _))
  exact ⟨(Nat.zero_le _).trans_lt hN,fun i t => ⟨anchor i t,bound i t⟩,rfl,hr bound⟩

theorem ManyEvenChosenInput.full {hf : A.det ≠ 0}
    (data : ManyEvenChosenInput prime place betti B A U hf) :
    ManyFullWindowInput betti B A U :=
  data.dyadic.rational.full

#print axioms ManyEvenChosenInput.dyadic
#print axioms ManyEvenChosenInput.full
end Q484.JointCrystal
