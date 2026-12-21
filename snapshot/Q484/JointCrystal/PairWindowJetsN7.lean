import Q484.Smooth.FourierWitness

namespace Q484.JointCrystal
open Q484.Smooth Q484.Arch Q484.FourierCut Matrix
variable {d L J N H m bad b : ℕ} {K mass B ε : ℝ}
    {G F : Type} [Group G] [Fintype G] [DecidableEq G] [Field F] [NeZero N]

set_option maxHeartbeats 1200000 in
theorem pairWindowJetsN7 {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (τ : F →+* ℂ) (χ : G → G →* Fˣ) (q : G → Fin d → ZMod N)
    (hq : Function.Bijective q) (M : Matrix (Fin d) (Fin d) ℂ)
    (x : G → Fin d → Fin N) (v : Fin d → Fin d → ℂ)
    (hphase : ∀ g (u : Fin d → ℤ), realPhase (Q484.FourierCut.gridPoint (x g)) u =
      τ (globalShiftChar χ q hq (fun i => (u i : ZMod N)) g : F))
    (hsymbol : ∀ u : Fin d → ℤ, complexSymbol v axisFrequency u =
      M *ᵥ (fun i => (u i : ℂ)))
    (hK : 0 ≤ K) (hv : ∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ K)
    (hm : L ≤ m^2) (badSet : Finset G) (hbad : badSet.card ≤ bad)
    (hpoint : ∀ g ∉ badSet, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (x g)) Ωᶜ)
    (Z : Matrix (JetIndex d J × G) (JetIndex d J × G) F)
    (jets : ∃ (a : G → (Fin d → ℕ) → F) (f : (Fin d → ℂ) → ℂ),
      Z = shiftedJet (jetIndices d J) (globalJetOrder G d J) 1 a ∧
      retainedJets Ω η L H b J v f ∧
      ∀ g ∉ badSet, ∀ k : Fin d → ℕ, (∑ i, k i) ≤ J →
        τ (a g k) = holoMultiDeriv v k f
          (fun j => (Q484.FourierCut.gridPoint (x g) j : ℂ)) / ∏ i, ((k i).factorial : ℂ))
    (hmass : (2 * (m : ℝ)^2 + 1)^d * 2^H ≤ mass)
    (hB : ((2 * (m : ℝ)^2 + 1)^d * 2^H) * (1 + K * L)^J ≤ B)
    (hε : (1 / 2 : ℝ)^b ≤ ε) :
    ∃ c : (Fin d → ℤ) → ℂ, (∑ u ∈ retainedModes d L, ‖c u‖) ≤ mass ∧
      let T := fourierRegister τ J χ q hq M L c
      (∀ i j, ‖T i j‖ ≤ B) ∧
      ∃ D E, Z.map τ = T + D + E ∧ D.rank ≤ bad * (jetIndices d J).card ∧
        ∀ i j, ‖E i j‖ ≤ ε := by
  obtain ⟨a,f,rfl,hr,hjet⟩ := jets
  obtain ⟨c,hc,ht,D,E,he,hd,heps⟩ :=
    fourierSingle τ χ q hq M x v hphase hsymbol hK hv hm badSet hbad a f hr hpoint hjet
  exact ⟨c,hc.trans hmass,fun i j => (ht i j).trans hB,D,E,he,hd,
    fun i j => (heps i j).trans hε⟩

#print axioms pairWindowJetsN7
end Q484.JointCrystal
