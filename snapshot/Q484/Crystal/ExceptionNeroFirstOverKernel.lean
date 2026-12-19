import Q484.Crystal.ExceptionNeroFirstKernelExcluded
import Q484.Crystal.ExceptionNeroFirstExtendOver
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

theorem firstOverKernel {I J H L F K : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype H]
    [Field L] [NumberField L] [Algebra L ℂ] [Field F] [NumberField F] [Algebra F ℂ]
    [Field K] [Algebra L F] [IsScalarTower L F ℂ] [Algebra L K] [IsAlgClosed K] {k d₀ : ℕ}
    (w : J → Fin (k+1) → I × Fin 4) (first : Fin (k+1)) (e : Coord I J ≃ Fin d₀)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ) (hB : ∀ l, (B l).det ≠ 0)
    (δ : ℂ) (hd : δ ≠ 0) (U : I → M₂) (hu : ∀ i, (U i).det = δ)
    (V : H → J × (Fin (k+1) → Fin 2) → L)
    (gen : ∀ W : Submodule L (J × (Fin (k+1) → Fin 2) → L), (∀ r, V r ∈ W) →
      (∀ (g : I → NeroSL L) x, x ∈ W → firstAct w (fun i => (g i).val) x ∈ W) →
        ∀ i, Pi.single i 1 ∈ W)
    (A₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (S : I × Fin 4 → M₂)
    (hx : ∀ l, S l * (A₀ l).map (algebraMap F ℂ) = (B l).map (Rat.castHom ℂ) * U l.1)
    (hS : ∀ l, (S l).det ≠ 0) (hA : ∀ l, (A₀ l).det = 1)
    (c : ℂ) (D₀ : Label I J → M₂) (hc : c ≠ 0) (hD₀ : ∀ l, (D₀ l).det ≠ 0)
    (Φ : J → (Fin (k+1) → Fin 2) → L)
    (M : Fin 4 → Matrix (Fin 2) (Fin 2) L)
    (r : H) (Y : I → NeroSL L) (hr : gateRead w Φ M (V r) Y ≠ 0)
    (hM : ∀ i, (M i).det = 1)
    (bal : ∀ j a, Φ j a ≠ 0 → ∀ i,
      ((univ.filter fun t => (w j t).1 = i).filter fun t => a t = 0).card =
      ((univ.filter fun t => (w j t).1 = i).filter fun t => a t = 1).card)
    (q : J → (Fin (k+1) → Fin 2) → ℚ) (a : ℂ) (ha : a ≠ 0)
    (norm : ∀ j b, (∑ t, (q j t : ℂ) * wordTensor w first D₀ j t b) =
      a * algebraMap L ℂ (Φ j b))
    (σ : F →+* K) (s : I → K) (hs : ∀ i, s i ≠ 0)
    (compat : ∀ z, σ (algebraMap L F z) = algebraMap L K z)
    (X : I → NeroSL K)
    (hk : 2 ≤ k+1)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (available : ∀ (E : IntermediateField F ℂ) [NumberField E] (τ : E →+* K),
      (∀ z, τ (algebraMap F E z) = σ z) → (∃ i : E, i^2 = -1) →
      ∀ (u : J × (Fin (k+1) → Fin 2) → E) (Γ : Label I J × Fin 5 → K),
      (∀ l, fiveShears (fun i => Γ (l,i)) * (A₀ (original w first l)).map σ =
        !![s (original w first l).1,0;0,(s (original w first l).1)⁻¹] *
          ((M (original w first l).2).map (algebraMap L K) * (X (original w first l).1).val)) →
      firstWindow w first e B (fun l => (A₀ l).map (algebraMap F E)) u S c D₀ τ Γ) :
    ∃ r, (∑ j, ∑ t, algebraMap L K (Φ j t) * (localTensor w
      (fun l => (M l.2).map (algebraMap L K) * (X l.1).val) j).mulVec
      (fun b => algebraMap L K (V r (j,b))) t) ≠ 0 := by
  obtain ⟨β,ind,alg,_,_⟩ := exceptionNeroWeightTable V
  obtain ⟨E,hE,b₀,u,imag,τ,_,hu',hw,ht,hi,_,hτ,hOver,_⟩ := firstExtendOver σ compat V β alg
  letI : NumberField E := hE
  letI : IsScalarTower L E ℂ := IsScalarTower.of_algebraMap_eq (fun a => (ht a).symm)
  let A := fun l => (A₀ l).map (algebraMap F E)
  have hx' (l) : S l * (A l).map (algebraMap E ℂ) = (B l).map (Rat.castHom ℂ) * U l.1 := by
    have e' : (A l).map (algebraMap E ℂ) = (A₀ l).map (algebraMap F ℂ) := by
      ext i j
      exact (IsScalarTower.algebraMap_apply F E ℂ _).symm
    rw [e', hx]
  have hA' (l) : (A l).det = 1 := by
    exact ((algebraMap F E).map_det (A₀ l)).symm.trans
      ((congrArg (algebraMap F E) (hA l)).trans (map_one _))
  refine firstKernelExcluded w first e B hB δ hd U hu β ind alg V gen A u hw S hx' hS hA'
    c D₀ hc hD₀ Φ M r Y hr hM b₀ hu' bal q a ha norm τ s hs hτ X imag hi hk flux seed ?_
  intro Γ hΓ
  apply available E τ hOver ⟨imag,hi⟩ u Γ
  intro l
  have e' (l) : (A l).map τ = (A₀ l).map σ := by
    ext i j
    exact hOver _
  rw [← e']
  exact hΓ l

#print axioms firstOverKernel
end Q484.Crystal.NeroFirstCopy
