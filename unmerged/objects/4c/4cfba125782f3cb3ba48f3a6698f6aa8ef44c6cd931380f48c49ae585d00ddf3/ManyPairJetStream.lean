import Q484.JointCrystal.ManyPairJetOnly
import Q484.SingleCrystal.ManyDyadicStreamAt
import Q484.JointCrystal.CurveBoxCoefficients
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Criterion
open Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter
open Q484.SingleCrystal NumberField Q484.Smooth Q484.Tensor Q484.MovingCompare
open Q484.Division Q484.Readout
attribute [local instance] primeFact weierstrassAction
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : Type} [Field K] [NumberField K]
  {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [IsGalois K Ω] [CharZero Ω] [IsAlgClosed Ω]
  {E : Option ι → WeierstrassCurve.Affine K} {betti : ∀ i, CurveBetti (E i) Ω}
  {L : Type} [Field L] [CharZero L] {B : ι → Frame L} {A : Frame ℂ} {U : ι → Frame ℂ}
  {Base : Type} [Field Base] [NumberField Base]
  {prime : ℕ} [Fact prime.Prime] {place : Ideal (𝓞 Base)} [place.IsMaximal]
  [place.LiesOver (Ideal.span {(prime : ℤ)})]

def ManyPairJetStream (prime : ℕ) [Fact prime.Prime]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(prime : ℤ)})]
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
        let F := fun r => stageSystem x G (d^(2*m)) (level b (d^(2*m))) (cutoff b) r (j r)
        let N := fun r => Q484.Main.sampledIndex (F r) (P r) (q r)
        ∃ (a power ef en nv cap fieldExp : ℕ) (α β C D₀ cost growth fieldBound : ℝ),
          0 < a ∧ 2 ≤ power ∧ 11 ≤ cap ∧ 0 < α ∧ 0 < β ∧ 0 ≤ C ∧ β+C+3 < D₀ ∧ 0 ≤ growth ∧ growth+1 < β ∧
          ∀ᶠ r in atTop,
            ∀ h : ∀ i t, anchor i t < (N r)^a + 1,
              let y : ManyNode ι ((N r)^a) := fun i t => ⟨anchor i t,h i t⟩
              ManyDyadicStreamAt prime place power ef en nv cap β C D₀ cost α growth fieldExp fieldBound
                m A B f y (equationSpace ℂ (F r)) Φ (N r) (degree b r (j r))

theorem ManyPairJetStream.jetOnly {hf : A.det ≠ 0}
    (data : ManyPairJetStream prime place B A U hf) :
    ManyPairJetOnly prime place B A U hf := by
  intro f anchor ha m c e Φ d b x G
  obtain ⟨l,hl,build⟩ := data f anchor ha
  refine ⟨l,hl,?_⟩
  intro j q P inst sel full F N
  obtain ⟨a,k,ef,en,nv,cap,fieldExp,α,β,C,D₀,cost,growth,fieldBound,
    ha₀,hk,hcap,hα,hβ,hC,hD,hgrowth,hwide,rows⟩ := build j q P sel full
  refine ⟨a,k,ef,ef,en,nv,cap,α,β,C,D₀,cost,ha₀,by omega,hα,hβ,hC,hD,?_⟩
  have hd : 0 < d := Fintype.card_pos_iff.mpr ⟨(none,0,0)⟩
  have hm : 0 < m := Nat.succ_pos _
  have hb : 0 < b := by unfold b; positivity
  have scale := curveBoxScales hb sel
  filter_upwards [rows,manyDyadicStreamAt_endpoint prime place k ef en nv cap β C D₀ cost
    α growth fieldExp fieldBound m A B f scale hα hgrowth hwide hk hcap] with n row endpoint
  intro h y
  exact endpoint y (equationSpace ℂ (F n)) Φ (row h)

#print axioms ManyPairJetStream.jetOnly
end Q484.JointCrystal
