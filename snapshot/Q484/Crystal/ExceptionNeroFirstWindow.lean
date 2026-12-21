import Q484.Crystal.ExceptionNeroFirstBoth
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

def firstWindowAtN7 {I J F₀ L₀ : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Field F₀] [NumberField F₀] [Algebra F₀ ℂ] [Field L₀] {k d₀ : ℕ}
    (w : J → Fin (k+1) → I × Fin 4) (first : Fin (k+1)) (e : Coord I J ≃ Fin d₀)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (A₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) F₀)
    (u : J × (Fin (k+1) → Fin 2) → F₀)
    (S : I × Fin 4 → M₂) (c : ℂ) (D₀ : Label I J → M₂)
    (τ : F₀ →+* L₀) (Γ : Label I J × Fin 5 → L₀) : Prop :=
  let b := 100 * d₀^(k+1) * (k+1)
  let d := Fintype.card (Fin (k+1) → Fin d₀)
  let h := (Q484.Tensor.tensorMatrix (k+1) (physical w first S e)).mulVec
    (algebraMap F₀ ℂ ∘ firstA w first A₀ e u)
  ∀ mark, h mark ≠ 0 →
    ∃ (v₀ : Ideal (𝓞 F₀)) (hmx : v₀.IsMaximal) (hl : v₀.LiesOver (Ideal.span {(3 : ℤ)})),
      letI := hmx
      letI := hl
      ∃ (ef power : ℕ) (K₁ C₁ budget T₁ A₁ C₂ : ℝ),
        0 ≤ C₁ ∧ 49 ≤ T₁ ∧ 45 ≤ budget ∧
        firstAvailable k (sourceT w first e B) h mark (firstInitialRows w first e)
          (p := 3) b d (by decide) (fun r j => primeWindowSet (window b r j)) F₀
          (receivePolynomial e (receiveShears F₀)) (firstA w first A₀ e u)
          (receiveMatrix e c D₀) τ Γ ef power K₁ C₁ budget T₁ A₁ C₂ v₀

def firstWindow {I J F₀ L₀ : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Field F₀] [NumberField F₀] [Algebra F₀ ℂ] [Field L₀] {k d₀ : ℕ}
    (w : J → Fin (k+1) → I × Fin 4) (first : Fin (k+1)) (e : Coord I J ≃ Fin d₀)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (A₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) F₀)
    (u : J × (Fin (k+1) → Fin 2) → F₀)
    (S : I × Fin 4 → M₂) (c : ℂ) (D₀ : Label I J → M₂)
    (τ : F₀ →+* L₀) (Γ : Label I J × Fin 5 → L₀) : Prop :=
  ∃ (R : Type) (_ : Field R) (j : R →+* L₀) (τ₀ : F₀ →+* R)
      (Γ₀ : Label I J × Fin 5 → R), j.comp τ₀ = τ ∧
    (∀ l, fiveShears (fun i => j (Γ₀ (l,i))) = fiveShears (fun i => Γ (l,i))) ∧
    firstWindowAtN7 w first e B A₀ u S c D₀ τ₀ Γ₀

theorem firstReadLiftN7 {I J E R K : Type} [Fintype I] [DecidableEq I] [Fintype J] [Field E] [Field R] [Field K]
    {k d : ℕ} (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    (y : (Fin k → Fin d) → E) (Ψ : J → (Fin k → Fin 2) → E)
    (j : R →+* K) (τ₀ : E →+* R) (τ : E →+* K)
    (Γ₀ : Label I J × Fin 5 → R) (Γ : Label I J × Fin 5 → K)
    (ht : j.comp τ₀ = τ)
    (he : ∀ l, fiveShears (fun i => j (Γ₀ (l,i))) = fiveShears (fun i => Γ (l,i))) :
    j (eval₂Hom τ₀ Γ₀ (firstComplexPoly w first e (receivePolynomial e (receiveShears E)) y Ψ)) =
      eval₂Hom τ Γ (firstComplexPoly w first e (receivePolynomial e (receiveShears E)) y Ψ) := by
  have hom : j.comp (eval₂Hom τ₀ Γ₀) = eval₂Hom τ (j ∘ Γ₀) := by
    ext x
    · simpa only [RingHom.comp_apply, eval₂Hom_C] using DFunLike.congr_fun ht x
    · simp
  rw [← RingHom.comp_apply, hom, firstComplexEval, firstComplexEval, receiveShears_map,
    receiveShears_map]
  have same : (fun l => fiveShears (fun i => (j ∘ Γ₀) (l,i))) =
      (fun l => fiveShears (fun i => Γ (l,i))) := funext he
  rw [same]

#print axioms firstReadLiftN7

theorem firstWithWindow {I J H L F₀ L₀ : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype H]
    [Field L] [NumberField L] [Algebra L ℂ] [Field F₀] [NumberField F₀] [Algebra F₀ ℂ]
    [Field L₀] {k d₀ : ℕ}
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
    (imag : F₀) (himag : imag^2 = -1) (hk : 2 ≤ k+1)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (available : ∀ Γ : Label I J × Fin 5 → L₀,
      (∀ l, fiveShears (fun i => Γ (l,i)) * (A₀ (original w first l)).map τ =
        !![s (original w first l).1,0;0,(s (original w first l).1)⁻¹] *
          (g (original w first l).2 * X (original w first l).1)) →
      firstWindow w first e B A₀ u S c D₀ τ Γ) :
    (∑ j, ∑ t, τ (Ψ j t) * (localTensor w (fun l => g l.2 * X l.1) j).mulVec
        (fun b => τ (u (j,b))) t) ≠ 0 := by
  obtain ⟨hn,hf⟩ := firstNonzero w first e Φ M V β ind r Y hr A₀ hA (algebraMap F₀ ℂ) he Ψ hΨ bal u hw
  obtain ⟨Γ,hΓ,evalΓ⟩ := firstFiniteEval w first A₀ e τ Ψ s hs g X hA hg bal u
  have read := firstComplexRead w first e q (receivePolynomial e (receiveShears F₀))
    (firstA w first A₀ e u) Ψ (algebraMap F₀ ℂ) c D₀ a norm
  obtain ⟨⟨mark,hm⟩,bound,hz⟩ :=
    firstInitial w first e A₀ (algebraMap F₀ ℂ) u V β hw hn S hS hA
  obtain ⟨R,inst,j,τ₀,Γ₀,ht,heq,localWin⟩ := available Γ hΓ
  letI := inst
  obtain ⟨v₀,hmx,hl,ef,power,K₁,C₁,budget,T₁,A₁,C₂,hC₁,hT₁,hu₀,raw⟩ :=
    localWin mark hm
  let := hmx
  let := hl
  let b := 100 * d₀^(k+1) * (k+1)
  let d := Fintype.card (Fin (k+1) → Fin d₀)
  let pool := fun r j => primeWindowSet (window b r j)
  have hp : ∀ᶠ r in atTop, ∀ j < d, pool r j ⊆ primeWindowSet (window b r j) ∧
      (1:ℝ) * ((primeWindowSet (window b r j)).card : ℝ) ≤ ((pool r j).card : ℝ) :=
    Filter.Eventually.of_forall fun r j _ => ⟨le_rfl, by rw [one_mul]⟩
  have hb : 0 < b := by
    have hd₀ := Fin.pos (mark 0)
    unfold b
    positivity
  have span := firstSpan (d := d) (p := 3) mark (firstInitialRows w first e)
    pool hb w first e B hB δ hd U hu β ind alg V gen A₀ (algebraMap F₀ ℂ) u hw S hx c D₀
  have both := receiveShears_both F₀ e τ₀ Γ₀
  have nz := firstGrid (K := F₀) k (sourceT w first e B) _ (sourceT_det w first e B hB) mark
    (firstInitialRows w first e) bound hz (d := d) rfl hm (p := 3) (by decide) pool
    (δ := 1) zero_lt_one le_rfl hp (b := b) rfl
    (receivePolynomial e (receiveShears F₀)) (firstA w first A₀ e u) (receiveMatrix e c D₀)
    _ hf _ a ha read span τ₀ Γ₀ both.1 imag himag hk ef flux seed
    power K₁ C₁ hC₁ budget T₁ A₁ C₂ hT₁ hu₀ (receiveMatrix_det_ne_zero e c D₀ hc hD₀)
    both.2 v₀ raw
  intro hz'
  apply nz
  apply j.injective
  rw [map_zero, firstReadLiftN7 w first e _ Ψ j τ₀ τ Γ₀ Γ ht heq, evalΓ]
  exact hz'

#print axioms firstWithWindow
end Q484.Crystal.NeroFirstCopy
