import Q484.MixedFull.MixedCoordJet
import Q484.PositiveSection.ZeroJetFlowArch

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.PositiveSection Q484.Readout Q484.Geometry Q484.Local MvPolynomial
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

variable {n l : ℕ} {ρ K : Type} [Field K] [NumberField K] [Fintype ρ]

theorem mixedOtherWBounds {dim : ℕ} {T : Type} (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (P : Fin n → ρ → MvPolynomial ρ K) :
    ∃ (b : ℕ) (G : ℝ), 0 ≤ G ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      let W := fun a u => MvPolynomial.map (algebraMap K F) (mixedOtherW e h P a u)
      (∀ a u, (W a u).totalDegree ≤ b) ∧
      jointEnvelope (K := F) (fun z => ∃ a u c, (W a u).coeff c = z) G ∧
      ∀ (ψ : F →+* ℂ) a u c, ‖ψ ((W a u).coeff c)‖ ≤ Real.exp G := by
  let d := fun p : Fin l × (Unit ⊕ (Option (Fin dim) × ρ)) =>
    (mixedOtherW e h P p.1 p.2).totalDegree
  obtain ⟨H,hH,henv⟩ := zeroJetBaseChange (mixedOtherW e h P)
  obtain ⟨A,hA,harch⟩ := zeroJetBaseChangeArch (mixedOtherW e h P)
  refine ⟨Finset.univ.sup d,max H A,hH.trans (le_max_left _ _),?_⟩
  intro F _ _ _ W
  refine ⟨?_,?_,fun ψ a u c => (harch F ψ a u c).trans (Real.exp_le_exp.mpr (le_max_right _ _))⟩
  · intro a u
    simpa only [W,d,totalDegree,support_map_of_injective _ (algebraMap K F).injective] using
      (Finset.le_sup (f := d) (Finset.mem_univ (a,u)))
  · obtain ⟨f,a,hf,ha,hv,hw,cc⟩ := henv F
    exact ⟨f,a,hf,ha,hv,hw,fun s => (cc s).trans (le_max_left _ _)⟩

end Q484.Mixed
