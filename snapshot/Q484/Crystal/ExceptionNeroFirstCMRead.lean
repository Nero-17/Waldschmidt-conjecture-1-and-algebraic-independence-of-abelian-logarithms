import Q484.Crystal.ExceptionNeroFirstCMGeometry
import Q484.Crystal.ExceptionNeroFirstOverKernel
import Q484.Crystal.ExceptionNeroFirstModeUnit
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


def firstActualWindows {L F K : Type} [Field L] [Field F] [NumberField F] [Algebra F ℂ]
    [Field K] [Algebra L K] {m : ℕ} (w₀ : L)
    (δ : ℂ) (Ω' : Fin m × Fin 4 → M₂) (Ω₀ : M₂)
    (A : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (σ : F →+* K) (s : Fin m → K) (X : Fin m → NeroSL K) : Prop :=
  let M := neroModeMatrix (neroConcreteNormalize (neroConcreteP w₀))
    (neroConcreteNormalize (neroConcreteQ w₀))
  ∀ (k : ℕ), 2 ≤ k+1 →
    ∀ (J : Type) [Fintype J] [DecidableEq J] (word : J → Fin (k+1) → Fin m × Fin 4),
      let w := doubleWord word
      let first : Fin (k+1) := 0
      let e := Fintype.equivFin (Coord (Fin m) (Bool × J))
      (∃ d : Fin m → ℕ, (∀ i, 0 < d i) ∧ ∀ j i, Fintype.card {t // (w j t).1 = i} = 4*d i) →
      ∀ (E : IntermediateField F ℂ) [NumberField E] (τ : E →+* K),
      (∀ z, τ (algebraMap F E z) = σ z) → (∃ i : E, i^2 = -1) →
      ∀ (u : (Bool × J) × (Fin (k+1) → Fin 2) → E) (Γ : Label (Fin m) (Bool × J) × Fin 5 → K),
      (∀ l, fiveShears (fun i => Γ (l,i)) * (A (original w first l)).map σ =
        !![s (original w first l).1,0;0,(s (original w first l).1)⁻¹] *
          ((M (original w first l).2).map (algebraMap L K) * (X (original w first l).1).val)) →
      firstWindow w first e B (fun l => (A l).map (algebraMap F E)) u
        (fun l => δ • (Ω' l)⁻¹) δ (fun _ => δ • Ω₀⁻¹) τ Γ

theorem firstCMRead {L F K : Type} [Field L] [NumberField L] [Algebra L ℂ]
    [Field F] [NumberField F] [Algebra F ℂ] [Field K] [Algebra L F]
    [IsScalarTower L F ℂ] [Algebra L K] [IsAlgClosed K] {m : ℕ}
    (bar : L ≃+* L) (hb : ∀ x, bar (bar x) = x)
    (w₀ : L) (hw : bar w₀ = -w₀) (hsq : w₀^2 = -3)
    (basis : ∀ x : L, ∃ r s : ℚ, x = (r : L) + (s : L)*w₀)
    (δ : ℂ) (hd : δ ≠ 0)
    (Ω : Fin m → M₂) (Ω' : Fin m × Fin 4 → M₂) (Ω₀ : M₂)
    (A : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (hΩ : ∀ i, (Ω i).det = δ) (ha : ∀ l, (A l).det = 1)
    (hB : ∀ l, (B l).det = 1)
    (period : ∀ l, (A l).map (algebraMap F ℂ) * Ω l.1 = Ω' l * (B l).map (Rat.castHom ℂ))
    (C : Matrix (Fin 2) (Fin 2) ℚ) (hC : C*C=(-3:ℚ) • 1)
    (hΩ₀ : Ω₀.det = δ)
    (cm : !![algebraMap L ℂ w₀,0;0,-algebraMap L ℂ w₀] * Ω₀ =
      Ω₀ * C.map (Rat.castHom ℂ))
    (σ : F →+* K) (s : Fin m → K) (hs : ∀ i, s i ≠ 0)
    (compat : ∀ z, σ (algebraMap L F z) = algebraMap L K z)
    (X : Fin m → NeroSL K)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (available : firstActualWindows w₀ δ Ω' Ω₀ A B σ s X) :
    normReadN6 bar w₀ X := by
  intro n hn
  cases n with
  | zero => omega
  | succ k =>
    intro J fj dj word Φ w Ψ M count bal H fh V wit gen
    obtain ⟨Y,r,hr⟩ := wit
    obtain ⟨hu,_,hS,hx,hdet,q,a,hh,hq⟩ :=
      firstCMGeometry bar hb w₀ hw hsq basis δ hd Ω Ω' Ω₀ A B (algebraMap F ℂ)
        hΩ ha hB period C hC hΩ₀ cm word 0 Φ bal
    exact firstOverKernel w 0 (Fintype.equivFin _) B (fun l => by rw [hB]; exact one_ne_zero)
      δ hd (fun i => δ • (Ω i)⁻¹) hu V (by
        intro W incl inv i
        have g := gen W incl inv i
        convert g using 1 <;> congr 2 <;> exact Subsingleton.elim _ _) A (fun l => δ • (Ω' l)⁻¹) hx
      (fun l => by rw [hS]; exact hd) ha δ (fun _ => δ • Ω₀⁻¹) hd
      (fun _ => by rw [hdet]; exact hd) Ψ M r Y hr (firstModeUnit w₀ hsq)
      bal q a hh hq σ s hs compat X hn flux seed (available k hn J word count)

#print axioms firstCMRead
end Q484.Crystal.NeroFirstCopy
