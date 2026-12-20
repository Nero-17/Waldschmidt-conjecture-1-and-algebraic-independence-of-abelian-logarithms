import Q484.SingleCrystal.WindowBernardiStandard
namespace Q484.JointCrystal
open Q484.HeightFull PowerSeries Filter Topology Q484.Signed Q484.Height Q484.Mixed
open scoped Classical
set_option maxHeartbeats 2600000
set_option Elab.async false
local instance actualSecondPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable (W : WeierstrassCurve.Affine ℤ)

noncomputable def windowActualParameter (A : BernardiRationalPoints W) : ℚ :=
  -2 * (bernardiX A + (W.b₂ : ℚ)/12) /
    (2 * bernardiY A + (W.a₁ : ℚ) * bernardiX A + (W.a₃ : ℚ))

theorem windowActualSecond (p : Nat.Primes)
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point] (hW : W.Δ ≠ 0)
    (addition : rankAdditionSource) (localLog : rankLongSource)
    (lattice : ∀ g₂ g₃ : ℂ, g₂^3 - 27*g₃^2 ≠ 0 → ∃ L : PeriodPair, L.g₂ = g₂ ∧ L.g₃ = g₃)
    (sigma : rankSigmaSource)
    (K : Type) [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedAlgebra ℚ_[p.val] K]
    (logUnit : Kˣ →* Multiplicative K) (hg : NormalizedLog p.val (RingHom.id K) logUnit) :
    let chosen := standardWindowBernardi W p hW addition localLog lattice sigma K logUnit hg
    ∃ (P : PowerSeries ℚ) (_ : SigmaFormalChart (bernardiCurve W) P),
    let V := PowerSeries.map (algebraMap ℚ K) P + C ((W.b₂ : K)/12)
    chosen.sigma = (fun A => bernardiSum V (chosen.q A)) ∧
    ∃ t : BernardiRationalPoints W → K, ∀ A,
      t A = (∑' n : ℕ, PowerSeries.coeff n (derivative (bernardiSeries V)) * (chosen.q A)^n) /
        chosen.sigma A - 1 / (windowActualParameter W A : K) := by
  intro chosen
  obtain ⟨P,d,z,h,_,_,eq,_,hs,_⟩ :=
    (window_bernardi_witness W p hW addition localLog lattice sigma K logUnit hg).choose_spec
  refine ⟨P,d,?_,_,fun A => rfl⟩
  unfold chosen standardWindowBernardi
  rw [eq]
  exact hs

#print axioms windowActualSecond
end Q484.JointCrystal
