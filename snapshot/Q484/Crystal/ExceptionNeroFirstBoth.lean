import Q484.Crystal.ExceptionNeroFirstPhysical
import Q484.Crystal.ExceptionNeroFirstNonzero
import Q484.Crystal.ExceptionNeroFirstComplexRead
namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots
open Q484.OneEquation
open Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

open Q484.CompareFull Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Smooth Q484.Corners Q484.Compression

open Q484.MixedSlots Q484.Main Q484.Readout Q484.OneEquation Q484.Scales Filter MvPolynomial
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

theorem firstBoth {I J H L F₀ L₀ K : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype H]
    [Field L] [NumberField L] [Algebra L ℂ] [Field F₀] [NumberField F₀] [Algebra F₀ ℂ]
    [Field L₀] [Field K] [NumberField K] {k d₀ p b d : ℕ}
    (w : J → Fin (k+1) → I × Fin 4) (first : Fin (k+1)) (e : Coord I J ≃ Fin d₀)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ) (hB : ∀ l, (B l).det ≠ 0)
    (δ : ℂ) (hd : δ ≠ 0) (U : I → M₂) (hu : ∀ i, (U i).det = δ)
    (β : H → ℂ) (ind : LinearIndependent L β) (alg : ∀ r, IsAlgebraic ℚ (β r))
    (V : H → J × (Fin (k+1) → Fin 2) → L)
    (gen : ∀ W : Submodule L (J × (Fin (k+1) → Fin 2) → L), (∀ r, V r ∈ W) →
      (∀ (g : I → NeroSL L) x, x ∈ W → firstAct w (fun i => (g i).val) x ∈ W) →
        ∀ i, Pi.single i 1 ∈ W)
    (A₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) F₀)
    (u : J × (Fin (k+1) → Fin 2) → F₀) (hw : ∀ i, algebraMap F₀ ℂ (u i) = exceptionNeroWeighted V β i)
    (S : I × Fin 4 → M₂)
    (hx : ∀ l, S l * (A₀ l).map (algebraMap F₀ ℂ) = (B l).map (Rat.castHom ℂ) * U l.1)
    (hS : ∀ l, (S l).det ≠ 0) (hA : ∀ l, (A₀ l).det ≠ 0)
    (c : ℂ) (D₀ : Label I J → M₂) (hc : c ≠ 0) (hD₀ : ∀ l, (D₀ l).det ≠ 0)
    (Φ : J → (Fin (k+1) → Fin 2) → L)
    (M : Fin 4 → Matrix (Fin 2) (Fin 2) L)
    (r : H) (Y : I → NeroSL L) (hr : gateRead w Φ M (V r) Y ≠ 0)
    (he : ∀ l : I × Fin 4, algebraMap L ℂ (M l.2).det = algebraMap F₀ ℂ (A₀ l).det)
    (Ψ : J → (Fin (k+1) → Fin 2) → F₀)
    (hΨ : ∀ j a, algebraMap F₀ ℂ (Ψ j a) = algebraMap L ℂ (Φ j a))
    (bal : ∀ j a, Ψ j a ≠ 0 → ∀ i,
      ((univ.filter fun t => (w j t).1 = i).filter fun t => a t = 0).card =
      ((univ.filter fun t => (w j t).1 = i).filter fun t => a t = 1).card)
    (q : J → (Fin (k+1) → Fin 2) → ℚ) (a : ℂ) (ha : a ≠ 0)
    (norm : ∀ j b, (∑ t, (q j t : ℂ) * wordTensor w first D₀ j t b) =
      a * algebraMap F₀ ℂ (Ψ j b))
    (τ : F₀ →+* L₀) (s : I → L₀) (hs : ∀ i, s i ≠ 0)
    (g : Fin 4 → Matrix (Fin 2) (Fin 2) L₀) (X : I → Matrix (Fin 2) (Fin 2) L₀)
    (hg : ∀ l : I × Fin 4, (g l.2 * X l.1).det = τ (A₀ l).det)
    (hdim : d = Fintype.card (Fin (k+1) → Fin d₀))
    (hprime : p.Prime)
    (pool : ℕ → ℕ → Finset ℕ) [∀ r j, ∀ p : ↥(pool r j), Fact p.val.Prime]
    {density : ℝ} (hdensity : 0 < density) (hdensity1 : density ≤ 1)
    (hp : ∀ᶠ r in atTop, ∀ j < d, pool r j ⊆ primeWindowSet (window b r j) ∧
      density * ((primeWindowSet (window b r j)).card : ℝ) ≤ ((pool r j).card : ℝ))
    (hbdef : b = 100 * d₀^(k+1) * (k+1))
    (imag : F₀) (himag : imag^2 = -1) (hk : 2 ≤ k+1)
    (ef : ℕ) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (power : ℕ) (K₁ C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (budget T₁ A₁ C₂ : ℝ) (hT₁ : 49 ≤ T₁) (hu₀ : 45 ≤ budget)
    (v₀ : Ideal (𝓞 F₀)) [v₀.IsMaximal]
    [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (available : ∀ Γ : Label I J × Fin 5 → L₀,
      (∀ l, fiveShears (fun i => Γ (l,i)) * (A₀ (original w first l)).map τ =
        !![s (original w first l).1,0;0,(s (original w first l).1)⁻¹] *
          (g (original w first l).2 * X (original w first l).1)) →
      let h := (Q484.Tensor.tensorMatrix (k+1) (physical w first S e)).mulVec
        (algebraMap F₀ ℂ ∘ firstA w first A₀ e u)
      ∀ mark, h mark ≠ 0 →
        firstAvailable k (sourceT w first e B) h mark (firstInitialRows w first e)
          b d hprime pool K (receivePolynomial e (receiveShears F₀)) (firstA w first A₀ e u)
          (receiveMatrix e c D₀) τ Γ ef power K₁ C₁ budget T₁ A₁ C₂ v₀) :
    (∑ j, ∑ t, τ (Ψ j t) * (localTensor w (fun l => g l.2 * X l.1) j).mulVec
        (fun b => τ (u (j,b))) t) ≠ 0 := by
  obtain ⟨hn,hf⟩ := firstNonzero w first e Φ M V β ind r Y hr A₀ hA (algebraMap F₀ ℂ) he Ψ hΨ bal u hw
  obtain ⟨Γ,hΓ,evalΓ⟩ := firstFiniteEval w first A₀ e τ Ψ s hs g X hA hg bal u
  have read := firstComplexRead w first e q (receivePolynomial e (receiveShears F₀))
    (firstA w first A₀ e u) Ψ (algebraMap F₀ ℂ) c D₀ a norm
  have nz := firstPhysical (K := K) w first e B hB δ hd U hu β ind alg V gen A₀ u hw S hx
    hn hS hA c D₀ hc hD₀ _ hf _ a ha read τ Γ hdim hprime pool hdensity hdensity1 hp hbdef
    imag himag hk ef flux seed power K₁ C₁ hC₁ budget T₁ A₁ C₂ hT₁ hu₀ v₀ (available Γ hΓ)
  exact fun h => nz (evalΓ.trans h)

#print axioms firstBoth
end Q484.Crystal.NeroFirstCopy
