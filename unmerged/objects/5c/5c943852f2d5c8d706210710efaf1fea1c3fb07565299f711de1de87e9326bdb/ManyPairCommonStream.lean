import Q484.SingleCrystal.ManyPairJetStream
import Q484.SingleCrystal.ManyDyadicCommon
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

def ManyPairCommonStream (K : Type) [Field K] [NumberField K] [Algebra K ℂ] (prime : ℕ) [Fact prime.Prime]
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
        ∃ (a en nv fieldExp : ℕ) (α C power fieldBound : ℝ),
          0 < a ∧ 4 ≤ en ∧ 0 < α ∧ 0 ≤ C ∧ C + 12 ≤ power ∧
          ∀ᶠ r in atTop,
            ∀ h : ∀ i t, anchor i t < (N r)^a + 1,
              let z : ManyNode ι ((N r)^a) := fun i t => ⟨anchor i t,h i t⟩
              equationSpace ℂ (F r) ⊓ LinearMap.ker Φ.toLinearMap < equationSpace ℂ (F r) →
              ∀ y : ManyNode ι ((N r)^a) → Words ι m → ℂ, (∀ i, y i ∈ equationSpace ℂ (F r)) →
              (∀ i, Φ (y i) = 0) →
              (∀ i, ‖manyPhysicalJet m A (manyGridValue f) z i - y i‖ ≤ ((2:ℝ)^((N r)^4))⁻¹) →
              ManyDyadicCommon prime place (2*m) en nv
                α (C+5) fieldExp fieldBound K C power (N r) (degree b r (j r))
                (manyReceivingJet m B z (MvPolynomial.aeval (manyEntries Empty.elim B) f)
                  (manyGridValueOver L f z) = pureCoordinates (2*m) (manyDirection ι L))

theorem ManyPairCommonStream.jetStream [Algebra K ℂ] {hf : A.det ≠ 0}
    (data : ManyPairCommonStream K prime place B A U hf) :
    ManyPairJetStream prime place B A U hf := by
  intro f anchor ha m c e Φ d b x G
  obtain ⟨l,hl,build⟩ := data f anchor ha
  refine ⟨l,hl,?_⟩
  intro j q P inst sel full F N
  obtain ⟨a,en,nv,fieldExp,α,C,power,fieldBound,ha₀,hen,hα,hC,hpower,rows⟩ := build j q P sel full
  have hd : 0 < d := Fintype.card_pos_iff.mpr ⟨(none,0,0)⟩
  have hm : 0 < m := Nat.succ_pos _
  have hb : 0 < b := by unfold b; positivity
  have scale := curveBoxScales hb sel
  refine ⟨a,2*m,2*m*fieldExp+1,en,nv,11,fieldExp,α,C+7,1,C+12,C+6,C+5,fieldBound,
    ha₀,by omega,le_rfl,hα,by linarith,by norm_num,by linarith,by linarith,by linarith,?_⟩
  filter_upwards [rows,manyDyadicCommon prime place (2*m) (2*m*fieldExp+1) en nv 11
    (C+7) 1 (C+12) (C+6) scale α (C+5) fieldExp fieldBound K C power
    (by omega) (by norm_num) hen le_rfl hα (by norm_num) hC le_rfl
    (by linarith) (by linarith) (by linarith) hpower] with n row endpoint
  intro h z strict y mem zero near
  exact endpoint _ (row h strict y mem zero near)

#print axioms ManyPairCommonStream.jetStream
end Q484.JointCrystal
