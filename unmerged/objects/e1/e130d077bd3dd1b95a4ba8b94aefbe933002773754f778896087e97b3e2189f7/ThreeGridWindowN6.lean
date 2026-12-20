import Q484.Crystal.ExceptionNeroFirstGrid
import Q484.MixedSlots.ThreeShiftGraph
import Q484.MixedSlots.ThreeShiftReduction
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
set_option backward.isDefEq.respectTransparency true
theorem firstAvailable_of_models (k : ℕ) {d₀ : ℕ} {θ : Type} [Fintype θ] [DecidableEq θ]
    (T : Matrix (Fin d₀) (Fin d₀) (MvPolynomial θ ℚ)) (h : (Fin (k+1) → Fin d₀) → ℂ)
    (e : Fin (k+1) → Fin d₀) (initial : Set ((Fin (k+1) → Fin d₀) → ℤ))
    {p : ℕ} (b d : ℕ) (hprime : p.Prime)
    (pool : ℕ → ℕ → Finset ℕ) [∀ r j, ∀ p : ↥(pool r j), Fact p.val.Prime]
    (K : Type) [Field K] [NumberField K]
    {ι F₀ L₀ : Type} [Field F₀] [NumberField F₀] [Algebra F₀ ℂ] [Field L₀] [Fintype ι] [DecidableEq ι]
    (K₀ : Matrix (Fin d₀) (Fin d₀) (MvPolynomial ι F₀))
    (e₀ : (Fin (k+1) → Fin d₀) → F₀) (D : Matrix (Fin d₀) (Fin d₀) ℂ)
    (τ : F₀ →+* L₀) (Γ : ι → L₀) (ef power : ℕ) (K₁ C₁ u T₁ A₁ C₂ : ℝ)
    (v₀ : Ideal (𝓞 F₀)) [v₀.IsMaximal]
    [v₀.LiesOver (Ideal.span {(p : ℤ)})] (hk : 2 ≤ k+1) (hu : 45 ≤ u)
    (supply :
    letI : Fact p.Prime := ⟨hprime⟩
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

    let m := fun r => sampledIndex (F r) (P r) (q r)
    let N := fun r => (m r)^(k+1)
    ∀ (U : ∀ r, (E r ≃ₐ[K] E r) →* (Matrix (Fin d₀) (Fin d₀) (ZMod (N r)))ˣ),
    let ρ := fun r (l : ↥(P r)) => if hl : l.val ∣ N r then threeShiftRho (U r) hl (k+1) else 1;
      (∀ u : θ → ℤ, ∀ᶠ r in atTop, ∀ p : ↥(P r),
        ((L.map (eval u)).det : ZMod p.val) ≠ 0 →
        ∃ (g : (E r ≃ₐ[K] E r)) (M : Matrix (Fin d₀) (Fin d₀) (ZMod p.val)) (c : ZMod p.val),
          (L.map (eval u)).map (Int.castRingHom (ZMod p.val)) = c • M ∧
          ∀ v, ρ r p g v = (tensorMatrix (k+1) M).mulVec v) →
      (∃ c₀ : ℕ, 0 < c₀ ∧ ∀ᶠ r in atTop, ∀ [NeZero (N r)],
        ThreeModelAt K (E r) (k+1) d₀ (m r) (degree b r (j r):ℝ)
          ef power c₀ E₁ K₁ C₁ u T₁ A₁ C₂ ⊥ (fun γ => U r γ) h ∨
        ThreeModelAt K (E r) (k+1) d₀ (m r) (degree b r (j r):ℝ)
          ef power c₀ E₁ K₁ C₁ u T₁ A₁ C₂ ⊥ (fun γ => U r γ⁻¹) h) →
    (∀ A : (Fin (k+1) → Fin d₀) → MvPolynomial ι F₀,
      (fun w => eval₂Hom τ Γ (A w)) = (τ ∘ e₀) →
      (∀ (B : ℕ) (t : ℝ), ∃ᶠ r in atTop, ¬ p ∣ m r ∧
        ∃ S : AddSubgroup ((Fin (k+1) → Fin d₀) → ZMod ((m r)^(k+1))), S.index = m r ∧
          (∀ [NeZero ((m r)^(k+1))] [Fintype S],
            sampledBounds h (m r) (k+1) ((m r)^(k+1)) S) ∧
          GridTest (k+1) K₀ (algebraMap F₀ ℂ) D A (m r) (Q484.Scales.degree b r (j r)) B t S) →
      ∃ (ef₂ : ℕ) (ηWeight u₂ T₂ A₂ C₃ z₂ : ℝ),
      0 < ηWeight ∧ 45 ≤ u₂ ∧ 49 ≤ T₂ ∧ u₂+3 ≤ z₂ ∧ 10*c₁ ≤ z₂ ∧
      ∀ accuracy : ℝ, 0 < accuracy →
      ∃ (E₀ K₂ C₀ b₀ cGrid : ℝ),
      2*(2*(z₂+1)+1) ≤ E₀ ∧ 0 ≤ C₀ ∧ 43 ≤ b₀ ∧ b₀+5 ≤ z₂ ∧ b₀+2 ≤ cGrid ∧
      ∀ t : ℝ, ∃ᶠ r in atTop, ¬ p ∣ m r ∧
        ∃ S : AddSubgroup ((Fin (k+1) → Fin d₀) → ZMod ((m r)^(k+1))), S.index = m r ∧
          (∀ [NeZero ((m r)^(k+1))] [Fintype S],
            sampledBounds h (m r) (k+1) ((m r)^(k+1)) S) ∧
          GridTest (k+1) K₀ (algebraMap F₀ ℂ) D A (m r) (Q484.Scales.degree b r (j r)) 3 t S ∧
          ¬ NodeGrid F₀ m (fun r => Q484.Scales.degree b r (j r)) (k+1) d₀ p ef₂
            E₀ K₂ C₀ accuracy ι e₀ A b₀ cGrid (k+1) u₂ T₂ A₂ C₃ r
            K₀ D S τ Γ v₀) → result) → result) :
    firstAvailable k T h e initial b d hprime pool K K₀ e₀ D τ Γ ef power K₁ C₁ u T₁ A₁ C₂ v₀ := by
  unfold firstAvailable
  intro c₁ z E₁ den L hden hL j q hj hdeg sel scale small result run
  apply supply den L hden hL j q hj hdeg sel scale small result
  intro E _ _ _ _ _ _ _ P F m N U ρ action models recv
  obtain ⟨c₀,hc₀,hm⟩ := models
  let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
  choose B hcpl using fun r (l : ↥(P r)) => (W r l).exists_isCompl
  letI : ∀ r, ∀ l : ↥(P r), Fintype (B r l →ₗ[ZMod l.val] W r l) :=
    fun r l => Fintype.ofInjective (fun f : B r l →ₗ[ZMod l.val] W r l => ⇑f) DFunLike.coe_injective
  refine run (E := E) B hcpl ρ action ?_ recv
  refine three_graph_shifts sel scale hk hc₀ ef power E₁ K₁ C₁ u T₁ A₁ C₂ hu
    (K := K) (E := E) B hcpl ρ (fun r γ => U r γ) ?_ hm
  filter_upwards with r
  intro _ hd γ l v
  dsimp only [ρ]
  rw [dif_pos (hd l)]
  exact threeShiftReduction (U r) (hd l) (k+1) γ v

#print axioms firstAvailable_of_models
end Q484.Crystal.NeroFirstCopy




