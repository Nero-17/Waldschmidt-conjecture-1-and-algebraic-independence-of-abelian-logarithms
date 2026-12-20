import Q484.JointCrystal.ManyPairJetOnly
import Q484.JointCrystal.ManyPairRealField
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

theorem ManyPairJetOnly.canonical {hf : A.det ≠ 0}
    (jet : ManyPairJetOnly prime place B A U hf)
    (field : ManyPairRealField betti A U) :
    ManyPairCanonicalInput prime place betti B A U hf := by
  intro f anchor ha m c e Φ d b x G
  obtain ⟨l,hl,build⟩ := jet f anchor ha
  refine ⟨l,hl,?_⟩
  intro j q P inst sel primes
  refine ⟨?_,build j q P sel primes⟩
  let h₀ : Fin d ≃ Q484.CrystalFull.Letter ι := (Fintype.equivFin _).symm
  let r₀ := max (2*m+75) (154+3) + 8
  let ξ := Unit × Q484.Height.MarkedProjection.P (fun _ : Option ι × Fin 2 => Empty)
  have hm : 1 ≤ m := by unfold m; omega
  have hd : 0 < d := Fintype.card_pos_iff.mpr ⟨(none,0,0)⟩
  have hb : 0 < b := Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hd _)) (by omega)
  refine ⟨r₀,60*r₀,d,154,1,1,1,1,0,ξ,inferInstance,h₀,?_,le_rfl,?_⟩
  · unfold r₀
    omega
  intro F N W S pr B' h
  filter_upwards [(curveBoxScales hb sel).m_top.eventually (field m hm h₀ S)] with r ready
  intro nz hq hd' M _ _ _ _ _ τ ii hi ζ _ hζ _ _ hdisc ρ _ decode act _ z H _ s event _ _ _ _
  exact ready M hdisc (degree b r (j r)) H ρ decode ii hi ζ hζ event

#print axioms ManyPairJetOnly.canonical
end Q484.JointCrystal
