import Q484.MixedSlots.ExactOneEquation
import Q484.MixedSlots.ExactSpan
import Q484.MixedSlots.ExactGaloisWitness
import Q484.MixedSlots.GraphEither
import Q484.MixedSlots.GridSampled
import Q484.OneEquation.GraphEither
import Q484.OneEquation.PolyShiftExclusion
import Q484.OneEquation.OrdinaryTargets
import Q484.OneEquation.GridSupply
namespace Q484.MixedSlots
open Q484.OneEquation
open Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000

open Q484.CompareFull Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Smooth Q484.Corners Q484.Compression
theorem slotSupportedOneEquation (k : ℕ) {d₀ : ℕ} {θ : Type} [Fintype θ] [DecidableEq θ]
    (T : Matrix (Fin d₀) (Fin d₀) (MvPolynomial θ ℚ)) (h : (Fin (k+1) → Fin d₀) → ℂ)
    (hT : T.det ≠ 0) (e : Fin (k+1) → Fin d₀)
    (initial : Set ((Fin (k+1) → Fin d₀) → ℤ))
    (hbound : ∀ f ∈ initial, ∀ i, (f i).natAbs ≤ 1)
    (hz : ∀ f ∈ initial, integralForm ℂ f h = 0)
    {p b d : ℕ} (hd : d = Fintype.card (Fin (k+1) → (Fin d₀)))
    (he : h e ≠ 0)
    (hprime : p.Prime)
    (pool : ℕ → ℕ → Finset ℕ) [∀ r j, ∀ p : ↥(pool r j), Fact p.val.Prime]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ᶠ r in atTop, ∀ j < d, pool r j ⊆ primeWindowSet (window b r j) ∧
      δ * ((primeWindowSet (window b r j)).card : ℝ) ≤ ((pool r j).card : ℝ))
    (hbdef : b = 100 * d₀^(k+1) * (k+1)) {K : Type} [Field K] [NumberField K]
    {ι F₀ L₀ : Type} [Field F₀] [NumberField F₀] [Algebra F₀ ℂ] [Field L₀] [Fintype ι] [DecidableEq ι]
    (K₀ : Matrix (Fin d₀) (Fin d₀) (MvPolynomial ι F₀))
    (e₀ : (Fin (k+1) → Fin d₀) → F₀) (D : Matrix (Fin d₀) (Fin d₀) ℂ)
    (f : MvPolynomial ι F₀) (hf : f ≠ 0) (c : (Fin (k+1) → Fin d₀) → ℚ)
    (β : ℂ) (hb' : β ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ c (slotPolynomialSample (k+1) K₀ e₀ (algebraMap F₀ ℂ) D z) =
      β * eval₂Hom (algebraMap F₀ ℂ) z f)
    (v₁ v₂ : ι → ℂ) (hi : LinearIndependent ℂ ![slotPolynomialSample (k+1) K₀ e₀ (algebraMap F₀ ℂ) D v₁, slotPolynomialSample (k+1) K₀ e₀ (algebraMap F₀ ℂ) D v₂])
    {Λ : Type} [Finite Λ] {M C : Λ → Type} [∀ l, Fintype (M l)] [∀ l, Finite (C l)]
    (basis : ∀ l, M l → (Fin (k+1) → Fin d₀) → ℚ) (v : ∀ l, M l → C l → ℂ)
    (hv : ∀ l, LinearIndependent ℚ (v l))
    (units : ∀ l, ∀ a : C l, ∃ A ∈ Submodule.span ℂ (Set.range (slotSource (k+1) T)),
      A h = (fun i => ∑ j, v l j a * (basis l j i : ℂ)))
    (alg : ∀ l j a, IsAlgebraic ℚ (v l j a))
    (hs : ∀ z, slotPolynomialSample (k+1) K₀ e₀ (algebraMap F₀ ℂ) D z ∈ Submodule.span ℂ
      (Set.range fun t : Σ l, M l => fun i => (basis t.1 t.2 i : ℂ)))
    (τ : F₀ →+* L₀) (Γ : ι → L₀) (hdet : (K₀.map (eval₂Hom τ Γ)).det = 1)
    (imag : F₀) (himag : imag^2 = -1) (hk : 2 ≤ k+1)
    (ef : ℕ) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (power : ℕ) (K₁ C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (u T₁ A₁ C₂ : ℝ) (hT₁ : 49 ≤ T₁) (hu : 45 ≤ u)
    (available :
    let c₁ := ((2*(k+1+65):ℕ):ℝ)
    let z := max (10*c₁) (u+3)
    let E₁ := 2*(2*(z+1)+1)
    ∀ (den : ℕ) (L : Matrix (Fin d₀) (Fin d₀) (MvPolynomial θ ℤ)), 0 < den →
      (∀ x y, MvPolynomial.map (Int.castRingHom ℚ) (L x y) = den • T x y) →
    ∀ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop →
      Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop →
      (∀ᶠ r in atTop, Q484.General.DenseSelectedAt e h initial (k+1) p b d r (j r) (q r) (pool r (j r))) →
      PaperScale (fun r => sampledIndex (Q484.General.stageSystem h
        initial d (level b d) (cutoff b) r (j r)) (pool r (j r)) (q r))
        (fun r => degree b r (j r)) →
      ((fun r => Real.log ((2:ℝ)^Q484.Scales.count b r (j r))) =o[atTop]
        (fun r => Real.log (degree b r (j r) : ℝ))) →
    ∀ result : Prop, (
    ∀ {E : ℕ → Type} [∀ r, Field (E r)] [∀ r, NumberField (E r)]
    [∀ r, Algebra K (E r)] [∀ r, IsScalarTower ℚ K (E r)]
    [∀ r, FiniteDimensional K (E r)] [∀ r, IsGalois K (E r)]
    [∀ r, Fintype (E r ≃ₐ[K] E r)],
    let P := fun r => pool r (j r)

    let F := fun r => Q484.General.stageSystem h initial d (level b d) (cutoff b) r (j r)

    let W := fun r (p : ↥(P r)) => reducedEquationLattice p.val (F r)
    ∀ (B : ∀ r, ∀ p : ↥(P r), Submodule (ZMod p.val) ((Fin (k+1) → (Fin d₀)) → ZMod p.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (hcpl : ∀ r, ∀ p : ↥(P r), IsCompl (W r p) (B r p))
      (ρ : ∀ r, ∀ p : ↥(P r), (E r ≃ₐ[K] E r) →*
        (((Fin (k+1) → (Fin d₀)) → ZMod p.val) ≃ₗ[ZMod p.val] ((Fin (k+1) → (Fin d₀)) → ZMod p.val))),
      (∀ u : θ → ℤ, ∀ᶠ r in atTop, ∀ p : ↥(P r),
        ((L.map (eval u)).det : ZMod p.val) ≠ 0 →
        ∃ (g : (E r ≃ₐ[K] E r)) (M : Matrix (Fin d₀) (Fin d₀) (ZMod p.val)) (c : ZMod p.val),
          (L.map (eval u)).map (Int.castRingHom (ZMod p.val)) = c • M ∧
          ∀ v, ρ r p g v = (tensorMatrix (k+1) M).mulVec v) →
      (let m := fun r => sampledIndex (F r) (P r) (q r)
       let N := fun r => (m r)^(k+1)
       ∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r)
        (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ∃ g : (E r ≃ₐ[K] E r) → (Matrix (Fin d₀) (Fin d₀) (ZMod (N r)))ˣ,
          (∀ γ l v, residueMap (Fin (k+1) → Fin d₀) (hdv l)
            (Q484.Tensor.tensorRelabel (k+1) (g γ) v) =
              ρ r l γ (residueMap (Fin (k+1) → Fin d₀) (hdv l) v)) ∧
          let S := samplingSubgroup e (P r) haux hdv
            (fun l => pulledGraph (hcpl r l) (z l))
          SlotShiftAt K (E r) (k+1) d₀ (m r) (degree b r (j r):ℝ) ef power E₁ K₁ C₁ (u+1) T₁ A₁ C₂ S g h ∨
          SlotShiftAt K (E r) (k+1) d₀ (m r) (degree b r (j r):ℝ) ef power E₁ K₁ C₁ (u+1) T₁ A₁ C₂ S (fun γ => g γ⁻¹) h) →
    let m := fun r => sampledIndex (F r) (P r) (q r)
    (∀ A : (Fin (k+1) → Fin d₀) → MvPolynomial ι F₀,
      (fun w => eval₂Hom τ Γ (A w)) = (τ ∘ e₀) →
      ∃ (den₂ ef₂ : ℕ) (ηWeight u₂ T₂ A₂ C₃ z₂ : ℝ),
      0 < den₂ ∧ 0 ≤ ηWeight ∧ 45 ≤ u₂ ∧ 49 ≤ T₂ ∧ u₂+3 ≤ z₂ ∧ 10*c₁ ≤ z₂ ∧
      ∀ accuracy : ℝ, 0 < accuracy →
      ∃ (power₂ : ℕ) (E₀ K₂ C₀ b₀ cGrid : ℝ) (bound : ℕ),
      2*(2*(z₂+1)+1) ≤ E₀ ∧ 0 ≤ C₀ ∧ b₀+2 ≤ cGrid ∧
      ∀ᶠ r in atTop, ¬ p ∣ m r →
        ∀ S : AddSubgroup ((Fin (k+1) → Fin d₀) → ZMod ((m r)^(k+1))), S.index = m r →
          (∀ [NeZero ((m r)^(k+1))] [Fintype S],
            sampledBounds h (m r) (k+1) ((m r)^(k+1)) S) →
          GridSupply F₀ imag m (fun r => (Q484.Scales.degree b r (j r):ℝ)) (k+1) d₀ p ef₂
            power₂ E₀ z₂ K₂ C₀ ηWeight accuracy b₀ cGrid (k+1) den₂ u₂ T₂ A₂ C₃ r
            S K₀ D A bound) → result) → result) :
    eval₂Hom τ Γ f ≠ 0 := by
  have hd₀ : 0 < d₀ := Fin.pos (e 0)
  have hb : 0 < b := by rw [hbdef]; positivity
  exact slotExactOneEquation (K:=K) k T h hT e initial hbound hz hd he hprime pool hδ hδ1 hp hbdef
    K₀ e₀ D f hf c β hb' read v₁ v₂ hi
    (slotExactSpan (p:=p) (d:=d) (k+1) T h e initial pool hb basis v hv units alg
      (slotPolynomialSample (k+1) K₀ e₀ (algebraMap F₀ ℂ) D) hs)
    τ Γ hdet imag himag hk ef flux seed power K₁ C₁ hC₁ u T₁ A₁ C₂ hT₁ hu available

#print axioms slotSupportedOneEquation
end Q484.MixedSlots
