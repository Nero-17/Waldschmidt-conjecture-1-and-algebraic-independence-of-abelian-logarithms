import JActualMilneRate
namespace Q484.Spectral
open Filter Real Topology

def milneIntegerFlux : Prop :=
  ∀ (S W : Finset (ℝ × ℝ)), S.Nonempty → (∀ v ∈ W, v ≠ 0) →
    ∀ (N h rate : ℕ → ℕ) (M flux : ℕ → ℝ) (C : ℝ),
    0 < C → (∀ R, 0 < N R) → StrictMono N → Tendsto N atTop atTop → Tendsto rate atTop atTop →
    Tendsto (fun R => (log (2 + (h R : ℝ)) / log 2) / N R) atTop (𝓝 0) →
    (∀ᶠ R in atTop, boundary25Sample S W (N R) (h R) (rate R) (M R) C (flux R)) → (∀ R, M R < flux R) →
    ∃ loss : ℕ → ℝ, Tendsto (fun R => loss R / N R) atTop (𝓝 0) ∧
      ∀ᶠ R in atTop, flux R ≤ M R + loss R

theorem milneIntegerToInterior (ref : milneIntegerFlux) : milneBoundaryInterior := by
  intro S W hs hw N h rate M flux C hC hpos mono hn hr he ev hlt
  obtain ⟨k,hk,sample⟩ := milneSampleIntegerRate hr (Eventually.of_forall ev)
  exact (milneBoundaryLossIff N M flux hn).mp
    (ref S W hs hw N h k M flux C hC hpos mono hn hk he sample hlt)

theorem milneIntegerFluxIff : milneIntegerFlux ↔ ATG58Boundary71Plane25 := by
  constructor
  · intro ref
    exact milneBoundaryEpsilonIff.mp
      (milneBoundaryOfPositive (milneBoundaryOfInterior (milneIntegerToInterior ref)))
  · intro ref S W hs hw N h k M flux C _ _ mono hn hk he sample _
    exact ref S W hs hw N h (fun R => (k R : ℝ)) M flux C mono hn
      (tendsto_natCast_atTop_atTop.comp hk) he sample

end Q484.Spectral
