import Q484.Crystal.ExceptionNeroFirstWeightedKernel
import Q484.Crystal.ExceptionNeroFirstWindow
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

theorem firstKernelExcluded {I J H L F₀ L₀ : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype H]
    [Field L] [NumberField L] [Algebra L ℂ] [Field F₀] [NumberField F₀] [Algebra F₀ ℂ]
    [Field L₀] [Algebra L F₀] [IsScalarTower L F₀ ℂ] [Algebra L L₀] {k d₀ : ℕ}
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
    (hS : ∀ l, (S l).det ≠ 0) (hA : ∀ l, (A₀ l).det = 1)
    (c : ℂ) (D₀ : Label I J → M₂) (hc : c ≠ 0) (hD₀ : ∀ l, (D₀ l).det ≠ 0)
    (Φ : J → (Fin (k+1) → Fin 2) → L)
    (M : Fin 4 → Matrix (Fin 2) (Fin 2) L)
    (r : H) (Y : I → NeroSL L) (hr : gateRead w Φ M (V r) Y ≠ 0)
    (hM : ∀ i, (M i).det = 1)
    (b₀ : H → F₀) (hu' : ∀ i, u i = ∑ r, algebraMap L F₀ (V r i) * b₀ r)
    (bal : ∀ j a, Φ j a ≠ 0 → ∀ i,
      ((univ.filter fun t => (w j t).1 = i).filter fun t => a t = 0).card =
      ((univ.filter fun t => (w j t).1 = i).filter fun t => a t = 1).card)
    (q : J → (Fin (k+1) → Fin 2) → ℚ) (a : ℂ) (ha : a ≠ 0)
    (norm : ∀ j b, (∑ t, (q j t : ℂ) * wordTensor w first D₀ j t b) =
      a * algebraMap L ℂ (Φ j b))
    (τ : F₀ →+* L₀) (s : I → L₀) (hs : ∀ i, s i ≠ 0)
    (compat : ∀ z, τ (algebraMap L F₀ z) = algebraMap L L₀ z)
    (X : I → NeroSL L₀)
    (imag : F₀) (himag : imag^2 = -1) (hk : 2 ≤ k+1)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (available : ∀ Γ : Label I J × Fin 5 → L₀,
      (∀ l, fiveShears (fun i => Γ (l,i)) * (A₀ (original w first l)).map τ =
        !![s (original w first l).1,0;0,(s (original w first l).1)⁻¹] *
          ((M (original w first l).2).map (algebraMap L L₀) * (X (original w first l).1).val)) →
      firstWindow w first e B A₀ u S c D₀ τ Γ) :
    ∃ r, (∑ j, ∑ t, algebraMap L L₀ (Φ j t) * (localTensor w
      (fun l => (M l.2).map (algebraMap L L₀) * (X l.1).val) j).mulVec
      (fun b => algebraMap L L₀ (V r (j,b))) t) ≠ 0 := by
  let Ψ := fun j t => algebraMap L F₀ (Φ j t)
  have hΨ : ∀ j t, algebraMap F₀ ℂ (Ψ j t) = algebraMap L ℂ (Φ j t) :=
    fun j t => (IsScalarTower.algebraMap_apply L F₀ ℂ (Φ j t)).symm
  have hg (l : I × Fin 4) :
      ((M l.2).map (algebraMap L L₀) * (X l.1).val).det = τ (A₀ l).det := by
    rw [Matrix.det_mul, show ((M l.2).map (algebraMap L L₀)).det = algebraMap L L₀ (M l.2).det from ((algebraMap L L₀).map_det (M l.2)).symm, hM, map_one,
      (X l.1).property, hA, map_one, one_mul]
  by_contra! zero
  have hz := firstWeightedKernel w Φ M V X zero τ compat b₀ u hu' Ψ (fun _ _ => rfl)
  apply firstWithWindow w first e B hB δ hd U hu β ind alg V gen A₀ u hw S hx hS
    (fun l => by rw [hA]; exact one_ne_zero) c D₀ hc hD₀ Φ M r Y hr
    (fun l => by rw [hM,hA,map_one,map_one]) Ψ hΨ
    (fun j t ht => bal j t (fun z => ht (by simp [Ψ,z]))) q a ha
    (fun j t => by rw [hΨ]; exact norm j t) τ s hs
    (fun i => (M i).map (algebraMap L L₀)) (fun i => (X i).val) hg
    imag himag hk flux seed available
  exact hz

#print axioms firstKernelExcluded
end Q484.Crystal.NeroFirstCopy
