import Q484.MixedFull.MarkedDirections
import Q484.QuantFull.AnalyticRow
namespace Q484.Mixed
open Q484.Readout Q484.Main Q484.Arch Q484.Smooth Q484.QuantTheta Q484.FourierCut Filter Topology
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {I T F : Type} [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T] [Field F]
    {d N : ℕ} [NeZero N]
local notation "τ" => (2*Real.pi*Complex.I : ℂ)
local notation "A" => I ⊕ T
local notation "Y" => FullGrid A N
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem mixedAnalyticRow (J m ℓ R : ℕ) (σ : F →+* ℂ) (x : A → F)
    (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (Ψ : Matrix I I ℂ)
    (e : G ≃ Y) (s perm : Equiv.Perm Y) (ιe : Fin d ≃ Letter A)
    (P : Y → (Fin d → ℕ) → MvPolynomial A F)
    (ζ : Y → T → Fˣ) (a : T → ℤ) (order : ℕ) (ε W : ℝ)
    (V : Matrix (Fin d) (Fin d) ℂ) (chart cut : Finset Y)
    (Ω : Set (Fin d → ℝ)) (η : ℝ) (H bits : ℕ) (f : (Fin d → ℂ) → ℂ) :
    let M := ((periodDiagonal τ (τ • period Ψ τ⁻¹) * jetMatrix (fun i => σ (x i))).submatrix ιe ιe)ᵀ
    let flat := fun y : Y => fullGridEquiv _ N y ∘ ιe
    let c := fun y : Y => fun j => (Q484.FourierCut.gridPoint (flat (perm y)) j : ℂ)
    V * M = 1 →
    (∀ y, flat (perm (s (e y))) = residuePoint (g.val.mulVec y.toAdd)) →
    (∀ y, (perm y).1 = y.1) →
    (∀ y, Complex.exp (torusGridLinear ιe a (c y)) = ∏ i, σ (ζ y i : F) ^ a i) →
    chart.card * R^40 ≤ Fintype.card Y → cut.card * R^40 ≤ Fintype.card Y →
    retainedJets Ω η ℓ H bits J (symbolDirections M)
      (f * markedTorusSymbol (markLinear ιe) (torusGridLinear ιe a)
        (∑ r, (a r : ℂ) * σ (x (.inr r))) order) →
    (Fintype.card (JetIndex d J × G):ℝ)*(1/2:ℝ)^bits ≤ ε →
    (2*(m:ℝ)^2+1)^d * 2^H ≤ W →
    (∀ y ∉ cut, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (flat y)) Ωᶜ) →
    (∀ y ∉ chart, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (flat (perm y))) Ωᶜ →
      AnalyticAt ℂ f (c y) ∧
      (∀ᶠ z in 𝓝 (0 : Fin d → ℂ), HasSum (fun k => σ (MvPolynomial.eval x (P y k)) * ∏ i, z i ^ k i)
        (f (c y + ∑ i, z i • symbolDirections M i)))) →
    AnalyticRow J m ℓ R σ x g M e s P (fun y => y.1.val) ζ a (ιe.symm (.inl ()))
      (fun i => (gridWeight ιe a i : F)) order ε W := by
  intro M flat c hV hp hrow hz hchart hcut hjet hε hW htube hf
  obtain ⟨h₁,h₂⟩ := markedDirections ιe a Ψ (fun i => σ (x i))
  refine ⟨V,perm,flat,markLinear ιe,torusGridLinear ιe a,chart,cut,Ω,η,H,bits,f,
    hV,hp,hchart,hcut,hjet,h₁,?_,hε,hW,htube,?_⟩
  · intro i
    rw [map_intCast]
    exact h₂ i
  · intro y hy hyt
    refine ⟨?_,hz y,hf y hy hyt⟩
    exact (markLinear_center ιe (perm y)).trans (by rw [hrow])
#print axioms mixedAnalyticRow
end
end Q484.Mixed
