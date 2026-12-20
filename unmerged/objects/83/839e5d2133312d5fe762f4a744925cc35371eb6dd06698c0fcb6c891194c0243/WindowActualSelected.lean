import Q484.SingleCrystal.WindowActualConverges
namespace Q484.JointCrystal
open Q484.HeightFull PowerSeries Filter Topology Q484.Signed Q484.Height Q484.Mixed
open scoped Classical TensorProduct
set_option maxHeartbeats 2600000
set_option Elab.async false
local instance actualSelectedPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable (W : WeierstrassCurve.Affine ℤ)

local notation "Wq" => (W.baseChange ℚ)
local notation "Idx" => Fin (Module.finrank ℚ (ℚ ⊗[ℤ] WeierstrassCurve.Affine.Point Wq))
local notation "pt" => windowBernardiLift Wq (windowIntegralEquiv W)
theorem windowActualSelected [Module.Finite ℤ (W.baseChange ℚ).Point] (p : Nat.Primes)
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
    ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 0 < m → k ∣ m → chosen.bound ∣ m →
      ∃ t : Idx → K, ∀ i : Idx,
        let A := m • pt i
        let q := chosen.q A
        A ≠ 0 ∧ (Nat.sqrt (bernardiX A).den : K) ≠ 0 ∧ chosen.sigma A ≠ 0 ∧
        (windowActualParameter W A : K) ≠ 0 ∧
        Summable (fun n => PowerSeries.coeff n (bernardiSeries V) * q^n) ∧
        Summable (fun n => PowerSeries.coeff n (derivative (bernardiSeries V)) * q^n) ∧
        t i = (∑' n : ℕ, PowerSeries.coeff n (derivative (bernardiSeries V)) * q^n) /
          chosen.sigma A - 1 / (windowActualParameter W A : K) := by
  intro chosen
  obtain ⟨P,d,hs,t,ht⟩ := windowActualSecond W p hW addition localLog lattice sigma K logUnit hg
  refine ⟨P,d,hs,?_⟩
  have hn (i : Idx) (n : ℕ) (hn : 0 < n) : n • pt i ≠ 0 := by
    exact (windowBernardiIndependent Wq (windowIntegralEquiv W)
      (AddMonoidHom.id _) Function.injective_id n hn).ne_zero i
  have he : ∀ᶠ n : ℕ in atTop, ∀ i : Idx, windowActualParameter W (n • pt i) ≠ 0 :=
    eventually_all_finite.mpr fun i => windowSecondAvoid W _ (hn i)
  obtain ⟨k,hk⟩ := eventually_atTop.1 he
  refine ⟨k+1,Nat.succ_pos _,?_⟩
  intro m hm dvd hb
  refine ⟨fun i => t (m • pt i),?_⟩
  intro i A q
  obtain ⟨hd,hσ,_⟩ := chosen.regular A (chosen.mem m hb _) (hn i m hm)
  have hp := hk m (le_trans (Nat.le_succ _) (Nat.le_of_dvd hm dvd)) i
  change chosen.sigma A ≠ 0 at hσ
  have conv := windowActualConverges _ _ (show bernardiSum
    (PowerSeries.map (algebraMap ℚ K) P + C ((W.b₂ : K)/12)) q ≠ 0 from
    (congrFun hs A) ▸ hσ)
  exact ⟨hn i m hm,hd,hσ,Rat.cast_ne_zero.mpr hp,conv.1,conv.2,ht A⟩

#print axioms windowActualSelected
end Q484.JointCrystal
