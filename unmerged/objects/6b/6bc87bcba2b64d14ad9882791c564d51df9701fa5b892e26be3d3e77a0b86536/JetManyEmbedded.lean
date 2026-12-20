import Q484.CrystalFull.JetHeightMany
import Q484.CrystalFull.JetEmbeddedPrecision
import Q484.CrystalFull.JetCenter

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ ι κ F K : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K]

theorem jetMany_index (d : Option σ →₀ ℕ) (hd : d none = 0) :
    ∃ m : σ →₀ ℕ, m.mapDomain some = d := by
  classical
  induction d using Finsupp.induction with
  | zero => exact ⟨0,by simp⟩
  | single_add i n d _ hn ih =>
    cases i with
    | none => simp [hn] at hd
    | some j =>
      obtain ⟨m,hm⟩ := ih (by simpa using hd)
      exact ⟨Finsupp.single j n + m,by rw [Finsupp.mapDomain_add,Finsupp.mapDomain_single,hm]⟩

theorem jetMany_specialized (φ : F →+* K) (w : κ → F)
    (g : JetManyCoordinates ι κ → MvPowerSeries (Option σ) K)
    (hX : g (.inr none) = X none)
    (hw : ∀ s, jetCenter (g (.inr (some s))) = C (φ (w s)))
    (P : MvPolynomial (JetManyCoordinates ι κ) F) :
    jetCenter (MvPolynomial.aeval (g ∘ Sum.inl) (MvPolynomial.map φ
      (MvPolynomial.aeval (jetManyVars w) P))) =
    jetCenter (MvPolynomial.aeval g (MvPolynomial.map φ P)) := by
  have hx : jetCenter (g (.inr none)) = 0 := by
    rw [hX,← jetULift_X,jetCenter_lift]
    simp
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,hp,MvPolynomial.aeval_X,MvPolynomial.map_X]
    rcases i with i | (_ | s)
    · simp [jetManyVars]
    · simp [jetManyVars,hx]
    · rw [jetManyVars,MvPolynomial.map_C,MvPolynomial.aeval_C,hw]
      change _ * jetCenter (C (φ (w s))) = _
      rw [← jetULift_C,jetCenter_lift,PowerSeries.constantCoeff_C]

theorem jetManyEmbedded_coeff (φ : F →+* K) (w : κ → F)
    (D : Derivation F (MvPolynomial (JetManyCoordinates ι κ) F)
      (MvPolynomial (JetManyCoordinates ι κ) F))
    (P : MvPolynomial (JetManyCoordinates ι κ) F)
    (g : JetManyCoordinates ι κ → MvPowerSeries (Option σ) K)
    (hX : g (.inr none) = X none)
    (hw : ∀ s, jetCenter (g (.inr (some s))) = C (φ (w s)))
    (flow : ∀ i, pderiv none (g i) = jetEval φ g (D (MvPolynomial.X i)))
    (u : F) (H : ℕ) (d : Option σ →₀ ℕ) (hd : d none = 0) :
    coeff d (MvPolynomial.aeval (g ∘ Sum.inl)
      (MvPolynomial.map φ (MvPolynomial.aeval (jetManyVars w) (transportPolynomial D P u H)))) =
    finiteJet (MvPolynomial.map φ P) g d (φ u) H := by
  rw [← jetEval_transport φ g D flow P d hd,jetEval_map]
  obtain ⟨m,rfl⟩ := jetMany_index d hd
  rw [← jetCenter_coeff,← jetCenter_coeff,jetMany_specialized φ w g hX hw]

end Q484.CrystalFull
