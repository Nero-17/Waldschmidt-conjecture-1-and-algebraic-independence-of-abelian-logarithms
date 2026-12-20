import Q484.JointCrystal.ManyPairCanonicalStream
import Q484.JointCrystal.ManyPairStreamInput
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

def ManyPairCanonicalInput (prime : ℕ) [Fact prime.Prime]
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
        (∃ (d₀ exponent cc b₀ n₀ D₀ d₁ : ℕ) (Q₀ F₀ : ℝ) (ξ : Type) (inst : Fintype ξ)
            (h₀ : Fin d ≃ Q484.CrystalFull.Letter ι),
          letI : Fintype ξ := inst
          2*m+83 ≤ d₀ ∧ 60*d₀ ≤ exponent ∧
          let F := fun r => stageSystem x G (d^(2*m)) (level b (d^(2*m))) (cutoff b) r (j r)
          let N := fun r => (Q484.Main.sampledIndex (F r) (P r) (q r))^(2*m)
          let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
          ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
          ∀ (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (Words ι m → ZMod l.val))
            (h : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)), ∀ᶠ r in atTop,
            ∀ [NeZero (N r)] (hq : q r ∣ N r) (hd : ∀ l : ↥(P r), l.val ∣ N r)
              (M : IntermediateField K Ω) [FiniteDimensional K M] [IsGalois K M]
              [NumberField M] [IsScalarTower ℚ K M] [Fintype (M ≃ₐ[K] M)],
              let τ := ((algebraMap Ω ℂ).comp M.val.toRingHom).toRatAlgHom
              ∀ ii : K, τ (algebraMap K M ii) = Complex.I →
              ∀ ζ : M, ζ^(N r) = 1 → τ ζ = ZMod.stdAddChar (1 : ZMod (N r)) →
              Module.finrank K M ≤ N r ^ (1 + 4 * (Fintype.card ι + 1)) →
              unramifiedOutside K M (S ∪ (N r).primeFactors) →
              (Module.finrank ℚ M : ℝ) + Q484.Division.rootDiscr M ≤
                divisionBoundConstant K S * (N r : ℝ) ^ (1 + 4 * (Fintype.card ι + 1) + 1) →
              ∀ ρ : (M ≃ₐ[K] M) →* CoordinateAut (Q484.CrystalFull.Letter ι) (N r),
              (∀ g : Ω ≃ₐ[K] Ω, ρ (g.restrictNormal M) = manyNodeLetterAct betti (N r) (NeZero.ne _) g) →
              (∀ (g : Ω ≃ₐ[K] Ω) x i t, manyNodeDecode betti (N r) (ρ (g.restrictNormal M) x) i t =
                torsionTranslate (N r) g (manyNodeDecode betti (N r) x i t)) →
              let act := (orderedTensor (ZMod (N r)) (Q484.CrystalFull.Letter ι) (2*m)).comp ρ
              ∀ [Nonempty (Fin ⌈X (sampledIndex (F r) (P r) (q r))^3⌉₊)] (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
              let H := samplingSubgroup e (P r) hq hd (fun l => pulledGraph (h r l) (z l))
              (Finset.univ.image (fun g : M ≃ₐ[K] M =>
                H.map (act g).toAddEquiv.toAddMonoidHom)).card ≤ N r ^ (4 * (Fintype.card ι + 1)) →
              let s := sampledIndex (F r) (P r) (q r)
              let event := fun g : M ≃ₐ[K] M => complementEvent (W r) (B r) (h r)
                (fun l => reduceRepresentation (hd l) act) (Q484.Scales.count b r (j r)) g z
              (badSet event).Nonempty → H.index = s → ¬ l ∣ s →
                (∀ [Fintype H], sampledBounds (pairColumn m A U) s (2*m) (N r) H) →
                ManyPairCanonicalData (n:=m) h₀ A U d₀ exponent cc b₀ n₀ D₀ d₁ Q₀ F₀ ξ s
                (degree b r (j r)) H ρ event τ ζ) ∧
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


theorem ManyPairCanonicalInput.stream {hf : A.det ≠ 0}
    (data : ManyPairCanonicalInput prime place betti B A U hf)
    (he : ∀ i, A.det = (U i).det)
    (ell : ∀ i, (E i).IsElliptic)
    (imag : ∃ i : K, i ^ 2 = -1)
    (fw : ∀ M : IntermediateField K Ω, ∀ [NumberField M], Q484.Local.complexBallApproximation M) :
    ManyPairStreamInput prime place betti B A U hf := by
  intro f anchor ha m c e Φ d b x G
  obtain ⟨l,hl,all⟩ := data f anchor ha
  refine ⟨l,hl,?_⟩
  intro j q P inst sel primes
  obtain ⟨⟨d₀,exponent,cc,b₀,n₀,D₀,d₁,Q₀,F₀,ξ,fin,h₀,hd₀,hex,build⟩,jet⟩ :=
    all j q P sel primes
  have hd : 0 < d := Fintype.card_pos_iff.mpr ⟨(none,0,0)⟩
  have hk : 2 ≤ 2*m := by unfold m; omega
  have hb : 0 < b := Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hd _)) (by omega)
  have hU : ∀ i, (U i).det ≠ 0 := fun i => (he i) ▸ hf
  exact ⟨ManyStreamModels.of_pair_canonical betti h₀ A U hf hU hb sel primes hk rfl
    d₀ exponent cc b₀ hd₀ hex n₀ D₀ d₁ Q₀ F₀ ξ ell imag fw build,jet⟩

#print axioms ManyPairCanonicalInput.stream
end Q484.JointCrystal
