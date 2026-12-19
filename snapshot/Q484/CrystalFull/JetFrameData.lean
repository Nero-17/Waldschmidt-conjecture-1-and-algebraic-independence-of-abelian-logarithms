import Q484.CrystalFull.JetTransportTail

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ ι F K : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K]

structure JetFrameData (σ K : Type*) [NormedField K] [IsUltrametricDist K] (u : K) where
  L : Matrix (Fin 2) (Fin 2) (PowerSeries K)
  B : Matrix (Fin 2) (Fin 2) K
  ξ : σ → Fin 2 → K
  c : jetConvergent u
  init : L.map PowerSeries.constantCoeff = 1
  conv : ∀ i j, L i j ∈ jetConvergent u
  inverse : jetEndpointMatrix u L conv * B = 1

open Matrix
variable {u : K}

def jetInvariantAt (z : Fin 3 → MvPowerSeries σ K) (c : K) (v : σ → Fin 2 → K) : Prop :=
  (∀ j, pderiv j (z 0) = z 1*C (v j 0)) ∧
  (∀ j, pderiv j (z 1) = (6*z 0^2-C c)*C (v j 0)) ∧
  (∀ j, pderiv j (z 2) = z 0*C (v j 0)+C (v j 1))

def jetFrameAlong (a : JetFrameData σ K u)
    (z : Fin 3 → MvPowerSeries (Option σ) K) : Prop :=
  (∀ j, pderiv (some j) (z 0) = z 1*jetULift (jetMovingColumn a.L (a.B *ᵥ a.ξ j) 0)) ∧
  (∀ j, pderiv (some j) (z 1) = (6*z 0^2-jetULift a.c.val)*
    jetULift (jetMovingColumn a.L (a.B *ᵥ a.ξ j) 0)) ∧
  (∀ j, pderiv (some j) (z 2) = z 0*jetULift (jetMovingColumn a.L (a.B *ᵥ a.ξ j) 0) +
    jetULift (jetMovingColumn a.L (a.B *ᵥ a.ξ j) 1))

theorem jetFrameData_values {ρ δ M : ℝ} (hr : 0 < ρ) (hd : 0 < δ) (hu : ‖u‖ < ρ)
    (a : JetFrameData σ K u) (z : Fin 3 → MvPowerSeries (Option σ) K)
    (T S : Fin 3 → MvPowerSeries σ K)
    (hz : ∀ i, (mixedJetRadius ρ δ hr hd).Bound (z i) M)
    (flow : jetFrameAlong a z)
    (hT : jetInvariantAt T (PowerSeries.constantCoeff a.c.val) (fun j => a.B *ᵥ a.ξ j))
    (hS : jetInvariantAt S (jetAt u a.c) a.ξ)
    (t : ∀ i, PowerSeries.constantCoeff (jetZeroRestriction (z i)) = constantCoeff (T i))
    (s : ∀ i, (∑' n, PowerSeries.coeff n (jetZeroRestriction (z i)) * u^n) = constantCoeff (S i)) :
    (∀ i, jetCenter (z i) = T i) ∧ (∀ i, jetEndpoint u (z i) = S i) := by
  obtain ⟨ht0,ht1,ht2⟩ := jetCenter_frame a.L a.init a.B a.ξ (z 0) (z 1) (z 2) a.c.val
    flow.1 flow.2.1 flow.2.2 (T 0) (T 1) (T 2) (t 0) (t 1) (t 2) hT.1 hT.2.1 hT.2.2
  obtain ⟨hs0,hs1,hs2⟩ := jetFrame_endpoint u a.L a.conv a.B a.inverse a.ξ hr hd hu
    (z 0) (z 1) (z 2) (hz 0) (hz 1) (hz 2) a.c flow.1 flow.2.1 flow.2.2
    (S 0) (S 1) (S 2) (s 0) (s 1) (s 2) hS.1 hS.2.1 hS.2.2
  constructor
  · intro i
    fin_cases i
    · exact ht0
    · exact ht1
    · exact ht2
  · intro i
    fin_cases i
    · exact hs0
    · exact hs1
    · exact hs2

end Q484.CrystalFull
