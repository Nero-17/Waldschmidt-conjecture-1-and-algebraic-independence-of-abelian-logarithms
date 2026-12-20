import Q484.CrystalFull.JetChange
import Q484.CrystalFull.JetSlice
import Q484.CrystalFull.JetEndpointRing
import Q484.CrystalFull.JetCommon
namespace Q484.CrystalFull
open MvPowerSeries
variable {σ I K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

noncomputable def jetEndpoint (u : K) (f : MvPowerSeries (Option σ) K) : MvPowerSeries σ K :=
  fun d => ∑' n, coeff (d.mapDomain some + Finsupp.single none n) f * u^n

theorem jetEndpoint_change {ρ δ M : ℝ} (hr : 0 < ρ) (hd : 0 < δ)
    (u : K) (hu : ‖u‖ < ρ) (f : MvPowerSeries (Option σ) K)
    (hf : (mixedJetRadius ρ δ hr hd).Bound f M) :
    JetChange (jetConvergent u) (jetAt u) (jetSlice f) (jetEndpoint u f) := by
  refine JetChange.of_coeff fun d => ?_
  have h : (d.mapDomain some) none = 0 := by
    have e := congrArg (fun q : Option σ →₀ ℕ => q none) (jetSlice_index d 0)
    simpa using e.symm
  have mem : coeff d (jetSlice f) ∈ jetConvergent u := by
    rw [mem_jetConvergent]
    simp only [jetSlice_coeff]
    exact mixedJetSummable hr hd f hf _ h u hu
  refine ⟨⟨_,mem⟩,rfl,?_⟩
  rw [jetAt_apply]
  change (∑' n, PowerSeries.coeff n (coeff d (jetSlice f)) * u^n) =
    ∑' n, coeff (d.mapDomain some + Finsupp.single none n) f * u^n
  simp only [jetSlice_coeff]

theorem jetSlice_constant (a : K) :
    jetSlice (C (σ := Option σ) a) = C (PowerSeries.C a) := by
  rw [← jetULift_C,jetSlice_jetULift]

theorem jetEndpoint_polynomial
    (u : K) (g : I → MvPowerSeries (Option σ) K)
    (hg : ∀ i, JetChange (jetConvergent u) (jetAt u) (jetSlice (g i)) (jetEndpoint u (g i)))
    (P : MvPolynomial I K) :
    JetChange (jetConvergent u) (jetAt u) (jetSlice (MvPolynomial.eval₂ C g P))
      (MvPolynomial.eval₂ C (jetEndpoint u ∘ g) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂_C,MvPolynomial.eval₂_C,jetSlice_constant]
    obtain ⟨f,hf,he⟩ := jetAt_C u a
    rw [← hf,← he]
    exact JetChange.const f
  | add p q hp hq =>
    rw [MvPolynomial.eval₂_add,MvPolynomial.eval₂_add,map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_mul,map_mul,MvPolynomial.eval₂_X,
      MvPolynomial.eval₂_X]
    exact hp.mul (hg i)

end Q484.CrystalFull
