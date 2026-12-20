import Q484.Crystal.ExceptionNeroNodeObstruction
import Q484.Crystal.ExceptionNeroActualLine
import Q484.Crystal.ExceptionNeroHodgeField
namespace Q484.Crystal
open Q484.MixedSlots
open Q484.OneEquation
open Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000

open Q484.CompareFull Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Smooth Q484.Corners Q484.Compression
open Q484.JointCrystal
def neroAndreNodeCondition {N L : Type} [Field N] [Algebra N ℂ] [Field L]
    (τ₀ : N →+* L) (Γ : Fin 3 × Fin 5 → L)
    (A : Fin 3 → Matrix (Fin 2) (Fin 2) N) : Prop :=
    ∃ F₀ : IntermediateField N ℂ, NumberField F₀ ∧
    ∃ (imag : F₀) (α : Fin 3 → F₀) (τ : F₀ →+* L),
    imag^2 = -1 ∧ algebraMap F₀ ℂ imag = Complex.I ∧
    LinearIndependent ℚ (algebraMap F₀ ℂ ∘ α) ∧
    (∀ a, τ (algebraMap N F₀ a) = τ₀ a) ∧
    ∀ [NumberField F₀] {d₀ : ℕ}
    (E : Fin 3 → Matrix (Fin d₀) (Fin 2) ℚ)
    (P : Fin 3 → Matrix (Fin 2) (Fin d₀) ℚ)
    (hproj : ∀ i j, P i * E j = if i = j then 1 else 0)
    (R : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ) (hr : ∀ i, (R i).det ≠ 0)
    (tag : Fin d₀ → Fin 3)
    (block : ∀ i j, tag j ≠ i → ∀ l, (E i * R i) j l = 0)
    (x : Fin 2 → ℂ) (hx : x ≠ 0)
    {p b d : ℕ} (hd : d = Fintype.card (Fin 2 → Fin d₀))
    (hprime : p.Prime)
    (pool : ℕ → ℕ → Finset ℕ) [∀ r j, ∀ p : ↥(pool r j), Fact p.val.Prime]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ᶠ r in atTop, ∀ j < d, pool r j ⊆ primeWindowSet (window b r j) ∧
      δ * ((primeWindowSet (window b r j)).card : ℝ) ≤ ((pool r j).card : ℝ))
    (hbdef : b = 100 * d₀^2 * 2) {K : Type} [Field K] [NumberField K]
    (D : Matrix (Fin d₀) (Fin d₀) ℂ) (U B : Matrix (Fin 2) (Fin 2) ℂ)
    (hD : ∀ i, D * (E i).map (Rat.castHom ℂ) = (E i).map (Rat.castHom ℂ) * U)
    (c : Matrix (Fin 2) (Fin 2) ℚ)
    (hc : ∀ i j, (c i j : ℂ) = B.det^2 *
      (B⁻¹ 0 i * B⁻¹ 1 j + B⁻¹ 1 i * B⁻¹ 0 j))
    (a b' : ℂ) (hB : B.det ≠ 0) (hU : U = B * !![a,0;0,b']) (hn : U.det ≠ 0)
    (ef : ℕ) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (power : ℕ) (K₁ C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (u T₁ A₁ C₂ : ℝ) (hT₁ : 49 ≤ T₁) (hu : 45 ≤ u)
    (hfull : (∑ i, E i * P i) = 1)
    (v₀ : Ideal (NumberField.RingOfIntegers F₀)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    , let v := fun i j => algebraMap N F₀ (A i j 0)
      let V := fun i => ((E i).map (Rat.castHom F₀)).mulVec (v i)
      let e₀ := fun r : Fin 2 → Fin d₀ => ∑ i, α i * (V i (r 0) * V i (r 1))
      ¬ (
    letI : Fact p.Prime := ⟨hprime⟩
    let T := neroSquareT (fun i => E i * R i) (fun i => (R i)⁻¹ * P i)
    let K₀ := neroSquareNode F₀ E P
    let h := neroSquareH (fun i => E i * R i) (algebraMap F₀ ℂ ∘ α) x
    let initial := neroSquareInitial tag
    ∀ e : Fin 2 → Fin d₀, h e ≠ 0 →
    neroSquareNodeAvailable (p:=p) (b:=b) (d:=d) K pool T K₀ h initial e e₀ D τ Γ imag ef power K₁ C₁ u T₁ A₁ C₂ v₀
    )

set_option Elab.async false in
theorem exceptionNeroAndreObstruction {E L κ V : Type}
    [Field E] [NumberField E] [Algebra E ℂ] [Field L] [CharZero L] [IsAlgClosed L]
    [AddCommGroup V] [Module L V]
    (deRham betti : Module.Basis (Fin 2) L V) (u₀ : κ → Module.End L V)
    (coeff : κ → Matrix (Fin 2) (Fin 2) (algebraicClosure ℚ L))
    (action : ∀ d j, u₀ d (betti j) =
      ∑ a, algebraMap (algebraicClosure ℚ L) L (coeff d a j) • betti a)
    (g : κ → Matrix (Fin 2) (Fin 2) L)
    (spanG : Submodule.span L (Set.range g) = ⊤)
    (alg : ∀ d a b, g d a b ∈ Set.range (algebraMap (algebraicClosure ℚ L) L))
    (X : Matrix (Fin 2) (Fin 2) L) (detX : X.det = 1)
    (inter : ∀ d, g d * X = X * LinearMap.toMatrix deRham deRham (u₀ d))
    (line : cmHodgeLine (algebraicClosure ℚ L)
      (LinearMap.toMatrix deRham betti (LinearMap.id : V →ₗ[L] V)))
    (τE : E →+* L) (Γ : Fin 3 × Fin 5 → L)
    (A₀ : Fin 3 → Matrix (Fin 2) (Fin 2) E) (hA : ∀ i, (A₀ i).det ≠ 0)
    (w : E) (hw : w^2 = -3) (s : L) (hscale : s ≠ 0)
    (compare : ∀ i, fiveShears (fun j => Γ (i,j)) * τE.mapMatrix (A₀ i) =
      !![s,0;0,s⁻¹] * τE.mapMatrix (neroSquareTrueMatrices w i) * X) :
    letI : Algebra E L := τE.toAlgebra
    ∃ N : IntermediateField E L, NumberField N ∧
    ∃ (σ : N →ₐ[E] ℂ) (τ₀ : N →+* L), (∀ a, τ₀ (algebraMap E N a) = τE a) ∧
    @neroAndreNodeCondition N L _ σ.toRingHom.toAlgebra _ τ₀ Γ (fun i => (algebraMap E N).mapMatrix (A₀ i)) := by
  have hx := (exceptionNeroActualLine (algebraicClosure ℚ L) deRham betti u₀ coeff action
    g spanG alg X detX inter).mp line
  letI : Algebra E L := τE.toAlgebra
  obtain ⟨N,hN,σ,τ₀,x,y,t,extτ,hA',hw',hxy,_,col,compare'⟩ :=
    exceptionNeroHodgeField τE Γ A₀ hA X (by rw [detX]; exact one_ne_zero) hx w hw s compare
  letI : NumberField N := hN
  letI : Algebra N ℂ := σ.toRingHom.toAlgebra
  refine ⟨N,hN,σ,τ₀,extτ,?_⟩
  exact exceptionNeroNodeObstruction τ₀ Γ (fun i => (algebraMap E N).mapMatrix (A₀ i))
    hA' X x y (algebraMap E N w) hw' hxy t s hscale col compare'

#print axioms exceptionNeroAndreObstruction
end Q484.Crystal

