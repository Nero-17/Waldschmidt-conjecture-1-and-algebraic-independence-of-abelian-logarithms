import Q484.JointCrystal.ManyRationalWindow
import Q484.SingleCrystal.DyadicEndpointInput
import Q484.SingleCrystal.RawEndpointInput
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Criterion
open Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter
open Q484.SingleCrystal NumberField Q484.Smooth Q484.Tensor Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

def ManyDyadicAt {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (power ef ep en nv cap : ℕ) (β C D₀ cost : ℝ) (q m : ℕ)
    {Space Index : Type} [NormedAddCommGroup Space] [NormedSpace ℂ Space]
    (sub : Submodule ℂ Space) (form : Space →L[ℂ] ℂ) (jet : Index → Space)
    (receiving : Prop) : Prop :=
  sub ⊓ LinearMap.ker form.toLinearMap < sub →
    ∀ y : Index → Space, (∀ i, y i ∈ sub) → (∀ i, form (y i) = 0) →
      (∀ i, ‖jet i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
        DyadicEndpointInput prime place power ef ep en nv cap β C D₀ cost q m receiving

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : Type} [Field K] [NumberField K]
  {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [Normal K Ω]
  {E : Option ι → WeierstrassCurve.Affine K} {betti : ∀ i, CurveBetti (E i) Ω}
  {L : Type} [Field L] [CharZero L] {B : ι → Frame L} {A : Frame ℂ} {U : ι → Frame ℂ}
  {Base : Type} [Field Base] [NumberField Base]
  {prime : ℕ} [Fact prime.Prime] {place : Ideal (𝓞 Base)} [place.IsMaximal]
  [place.LiesOver (Ideal.span {(prime : ℤ)})]

def ManyDyadicWindowInput (prime : ℕ) [Fact prime.Prime]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (betti : ∀ i, CurveBetti (E i) Ω)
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
        let F := fun r => stageSystem x G d (level b d) (cutoff b) r (j r)
        let N := fun r => Q484.Main.sampledIndex (F r) (P r) (q r)
        ∃ (a power ef ep en nv cap : ℕ) (α β C D₀ cost : ℝ) (degrees : ℕ → ℕ),
          PaperScale N degrees ∧ 0 < power ∧ 0 < α ∧ 0 < β ∧ 0 ≤ C ∧ β+C+3 < D₀ ∧
          ∀ᶠ r in atTop, 0 < N r ∧
            ∃ y : ManyNode ι ((N r)^a), manyNodeNat y = anchor ∧
              ManyDyadicAt prime place power ef ep en nv cap β C D₀ cost
                (upperQ α (N r) (degrees r)) (N r) (equationSpace ℂ (F r)) Φ
                (manyPhysicalJet m A (manyGridValue f) y)
                (manyReceivingJet m B y (MvPolynomial.aeval (manyEntries Empty.elim B) f)
                  (manyGridValueOver L f y) = Q484.Readout.pureCoordinates (2*m) (manyDirection ι L))

theorem ManyDyadicWindowInput.rational {hf : A.det ≠ 0}
    (data : ManyDyadicWindowInput prime place betti B A U hf) :
    ManyRationalWindowInput betti B A U hf := by
  intro f anchor ha
  obtain ⟨k,l,b,hk,hl,hb,src⟩ := data f anchor ha
  refine ⟨k,l,b,hk,hl,hb,?_⟩
  intro j q P inst sel full
  obtain ⟨models,a,power,ef,ep,en,nv,cap,α,β,C,D₀,cost,degrees,scale,hp,hα,hβ,hc,hD,rows⟩ :=
    src j q P sel full
  refine ⟨models,a,?_⟩
  filter_upwards [rows,rawEndpointStation prime place scale hp hα hβ hc hD cost ef ep en nv cap]
    with r hr price
  obtain ⟨hn,y,hy,model⟩ := hr
  refine ⟨y,hy,StationAt.arithmetic hn ?_⟩
  intro lt v hv hz near
  apply price
  apply UnscaledRawInput.toRaw prime place power ef ep en nv cap β C D₀ cost
  apply WaveEndpointInput.unscaled prime place power ef ep en nv cap β C D₀ cost
  exact DyadicEndpointInput.wave prime place power ef ep en nv cap β C D₀ cost _ _ _
    (model lt v hv hz near)

#print axioms ManyDyadicWindowInput.rational
end Q484.JointCrystal
