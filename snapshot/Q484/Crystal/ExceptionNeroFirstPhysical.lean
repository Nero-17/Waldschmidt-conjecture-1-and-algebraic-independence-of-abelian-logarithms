import Q484.Crystal.ExceptionNeroFirstSpan
import Q484.Crystal.ExceptionNeroFirstGrid
import Q484.Crystal.ExceptionNeroRealizationSourceDet
import Q484.Crystal.ExceptionNeroFirstInitial
import Q484.MixedSlots.ThreeGridDDetN6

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

theorem firstPhysical {I J H L F₀ L₀ K : Type} [Fintype I] [Fintype J] [Fintype H]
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
    (hn : exceptionNeroWeighted V β ≠ 0)
    (hS : ∀ l, (S l).det ≠ 0) (hA : ∀ l, (A₀ l).det ≠ 0)
    (c : ℂ) (D₀ : Label I J → M₂) (hc : c ≠ 0) (hD₀ : ∀ l, (D₀ l).det ≠ 0)
    (f : MvPolynomial (Label I J × Fin 5) F₀) (hf : f ≠ 0)
    (row : (Fin (k+1) → Fin d₀) → ℚ) (a : ℂ) (ha : a ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ row
       (slotPolynomialSample (k+1) (receivePolynomial e (receiveShears F₀))
         (firstA w first A₀ e u) (algebraMap F₀ ℂ) (receiveMatrix e c D₀) z) =
       a * eval₂Hom (algebraMap F₀ ℂ) z f)
    (τ : F₀ →+* L₀) (Γ : Label I J × Fin 5 → L₀)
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
    (available :
      let h := (Q484.Tensor.tensorMatrix (k+1) (physical w first S e)).mulVec
        (algebraMap F₀ ℂ ∘ firstA w first A₀ e u)
      ∀ mark, h mark ≠ 0 →
        firstAvailable k (sourceT w first e B) h mark (firstInitialRows w first e)
          b d hprime pool K (receivePolynomial e (receiveShears F₀)) (firstA w first A₀ e u)
          (receiveMatrix e c D₀) τ Γ ef power K₁ C₁ budget T₁ A₁ C₂ v₀) :
    eval₂Hom τ Γ f ≠ 0 := by
  obtain ⟨⟨mark,hm⟩,bound,hz⟩ :=
    firstInitial w first e A₀ (algebraMap F₀ ℂ) u V β hw hn S hS hA
  have hb : 0 < b := by
    rw [hbdef]
    have hd₀ := Fin.pos (mark 0)
    positivity
  have span := firstSpan (d := d) (p := p) mark (firstInitialRows w first e)
    pool hb w first e B hB δ hd U hu β ind alg V gen A₀ (algebraMap F₀ ℂ) u hw S hx c D₀
  have both := receiveShears_both F₀ e τ Γ
  exact firstGrid (K := K) k (sourceT w first e B) _ (sourceT_det w first e B hB) mark
    (firstInitialRows w first e) bound hz hdim hm hprime pool hdensity hdensity1 hp hbdef
    (receivePolynomial e (receiveShears F₀)) (firstA w first A₀ e u) (receiveMatrix e c D₀)
    f hf row a ha read span τ Γ both.1 imag himag hk ef flux seed
    power K₁ C₁ hC₁ budget T₁ A₁ C₂ hT₁ hu₀ (receiveMatrix_det_ne_zero e c D₀ hc hD₀)
    both.2 v₀ (available mark hm)

#print axioms firstPhysical
end Q484.Crystal.NeroFirstCopy
