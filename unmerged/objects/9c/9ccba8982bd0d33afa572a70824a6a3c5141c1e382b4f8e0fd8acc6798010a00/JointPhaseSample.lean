import Q484.CrystalFull.JointPhaseLetter
import Q484.Smooth.GlobalShiftIdeal
import Q484.JointCrystal.CurveBoxAtStage

namespace Q484.CrystalFull
open Q484.Readout Q484.Local Q484.FourierCut Q484.Smooth Q484.Arch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

variable {F I Γ T : Type} [Field F] {d N J : ℕ} [NeZero N]

theorem joint_sample_conjugates
    (q : T → MvPolynomial I F) (B : (Fin d → ZMod N) → I → (Fin d → ℕ) → F)
    (ψ : Γ → F →+* ℂ) (perm : Γ → Equiv.Perm (Fin d → ZMod N))
    (keep : (Fin d → ZMod N) → Prop)
    (z : (Fin d → ℂ) → I → ℂ) (v : Fin d → Fin d → ℂ)
    {Ω : Set (Fin d → ℝ)} {η ρ W : ℝ} (hg : generatorBalls z Ω η ρ W)
    (heta : 0 < η) (hW : 1 ≤ W)
    (L H b : ℕ)
    (hret : ∀ g t, retainedJets Ω η L H b J v (conjugatePolynomial (ψ g) (q t) z))
    (hs : ∀ g y, keep y →
      let x := Q484.FourierCut.gridPoint (torsionEquiv d N (perm g y))
      3 * η ≤ Metric.infDist x Ωᶜ →
      ∃ r R : ℝ, 0 < r ∧ r < R ∧
        (∀ a : Fin d → ℂ, ‖a‖ < R → ‖∑ j, a j • v j‖ ≤ ρ) ∧
        ∀ w : Fin d → ℂ, (∀ i, ‖w i‖ = 1) → ∀ u,
          HasSum (fun k => ψ g (B y u k) * ∏ j, ((r : ℂ) * w j) ^ k j)
            (z ((fun i => (x i : ℂ)) + ∑ j, ((r : ℂ) * w j) • v j) u)) :
    let Z := fun t => shiftedJet (jetIndices d J) (globalJetOrder (Fin d → ZMod N) d J) 1
      (fun y => letterCoeff (q t) (B y))
    ∀ g t, ∃ (p : MvPolynomial I F) (coeff : (Fin d → ZMod N) → (Fin d → ℕ) → F),
      Z t = shiftedJet (jetIndices d J) (globalJetOrder (Fin d → ZMod N) d J) 1 coeff ∧
      retainedJets Ω η L H b J v (conjugatePolynomial (ψ g) p z) ∧
      ∀ y, keep y →
        3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm g y))) Ωᶜ →
        ∀ k : Fin d → ℕ, (∑ j, k j) ≤ J →
          ψ g (coeff y k) =
            holoMultiDeriv v k (conjugatePolynomial (ψ g) p z)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm g y)) j : ℂ)) /
                ∏ j, ((k j).factorial : ℂ) := by
  intro Z g t
  refine ⟨q t,fun y => letterCoeff (q t) (B y),rfl,hret g t,?_⟩
  intro y hy hx k _
  obtain ⟨r,R,hr,hrR,hv,hsum⟩ := hs g y hy hx
  exact joint_letter_conjugate (q t) B (ψ g) y z v hg _
    ((show η < 3 * η by linarith).trans_le hx) hW hr hrR hv hsum k

end Q484.CrystalFull


