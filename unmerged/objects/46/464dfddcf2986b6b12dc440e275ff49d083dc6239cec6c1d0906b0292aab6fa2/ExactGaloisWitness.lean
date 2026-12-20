import Q484.MixedSlots.StoppingGalois
import Q484.MixedSlots.ExactWitness
import Q484.NodeVary.StoppingMoving
import Q484.Quant.Galois
import Q484.OneEquation.SelectedWitness
namespace Q484.MixedSlots
open Q484.OneEquation
open Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
theorem slotExactGaloisWitness (k : ℕ) {d₀ : ℕ} {θ : Type} [Fintype θ] [DecidableEq θ]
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
    {ι F₀ L₀ : Type} [Field F₀] [Field L₀] [Fintype ι] [DecidableEq ι]
    (K₀ : Matrix (Fin d₀) (Fin d₀) (MvPolynomial ι F₀))
    (e₀ : (Fin (k+1) → Fin d₀) → F₀) (σ : F₀ →+* ℂ) (D : Matrix (Fin d₀) (Fin d₀) ℂ)
    (f : MvPolynomial ι F₀) (hf : f ≠ 0) (c : (Fin (k+1) → Fin d₀) → ℚ)
    (β : ℂ) (hb' : β ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ c (slotPolynomialSample (k+1) K₀ e₀ σ D z) =
      β * eval₂Hom σ z f)
    (v₁ v₂ : ι → ℂ) (hi : LinearIndependent ℂ ![slotPolynomialSample (k+1) K₀ e₀ σ D v₁, slotPolynomialSample (k+1) K₀ e₀ σ D v₂])
    (span : ∀ (j q : ℕ → ℕ),
      Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop →
      (∀ᶠ r in atTop, DenseSelectedAt e h initial (k+1) p b d r (j r) (q r) (pool r (j r))) →
      ∀ R : ℕ → ℕ, Tendsto R atTop atTop →
      let H := fun r => Q484.General.stageSystem h initial d (level b d) (cutoff b) (R r) (j (R r))
      (∀ᶠ r in atTop, SlotStoppedAt (k+1) T h p (stageSize d (level b d (R r)) (j (R r)))
        (degree b (R r) (j (R r))) (sampledIndex (H r) (pool (R r) (j (R r))) (q (R r))) initial (H r)) →
      ∀ᶠ r in atTop, ∀ z, slotPolynomialSample (k+1) K₀ e₀ σ D z ∈ equationSpace ℂ (H r))
    (τ : F₀ →+* L₀) (Γ : ι → L₀) (hdet : (K₀.map (eval₂Hom τ Γ)).det = 1)
    (zero : eval₂Hom τ Γ f = 0) :
    ∃ (den : ℕ) (L : Matrix (Fin d₀) (Fin d₀) (MvPolynomial θ ℤ)), 0 < den ∧
      (∀ x y, MvPolynomial.map (Int.castRingHom ℚ) (L x y) = den • T x y) ∧
    ∃ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop ∧
      (∀ᶠ r in atTop, Q484.General.DenseSelectedAt e h initial (k+1) p b d r (j r) (q r) (pool r (j r))) ∧
      PaperScale (fun r => sampledIndex (Q484.General.stageSystem h
        initial d (level b d) (cutoff b) r (j r)) (pool r (j r)) (q r))
        (fun r => degree b r (j r)) ∧
      ((fun r => Real.log ((2:ℝ)^Q484.Scales.count b r (j r))) =o[atTop]
        (fun r => Real.log (degree b r (j r) : ℝ))) ∧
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
          ((univ.filter (fun γ : (E r ≃ₐ[K] E r) => γ ≠ 1 ∧ slotMoving (m := m r) S g h
            (degree b r (j r) : ℝ) (1/2) γ)).card : ℝ) <
            (degree b r (j r) : ℝ)^(-exponent d₀ (k+1)) * (Module.finrank ℚ (E r) : ℝ)) →
    let m := fun r => sampledIndex (F r) (P r) (q r)
    ∃ A : (Fin (k+1) → Fin d₀) → MvPolynomial ι F₀,
      (fun w => eval₂Hom τ Γ (A w)) = (τ ∘ e₀) ∧
      ∀ (B : ℕ) (t : ℝ), ∃ᶠ r in atTop, ¬ p ∣ m r ∧
        ∃ S : AddSubgroup ((Fin (k+1) → Fin d₀) → ZMod ((m r)^(k+1))), S.index = m r ∧
          (∀ [NeZero ((m r)^(k+1))] [Fintype S],
            sampledBounds h (m r) (k+1) ((m r)^(k+1)) S) ∧
          GridTest (k+1) K₀ σ D A (m r) (Q484.Scales.degree b r (j r)) B t S := by
  obtain ⟨den,L,hden,hL,j,q,hN,hD,sel,scale,small,run⟩ :=
    slotStoppingGalois (K := K) k T h hT e initial hbound hz hd he hprime pool hδ hδ1 hp hbdef
  refine ⟨den,L,hden,hL,j,q,hN,hD,sel,scale,small,?_⟩
  intro E _ _ _ _ _ _ _ P F W B _ hcpl ρ action models m
  obtain ⟨R,hR,hs⟩ := run (E := E) B hcpl ρ action models
  have card : d = d₀^(k+1) := by simpa using hd
  have pos : 0 < d₀ := Fin.pos (e 0)
  have hb : 0 < b := by rw [hbdef]; positivity
  exact slotExactWitness k K₀ e₀ σ D T h f hf c β hb' read v₁ v₂ hi
    initial card hb hN sel scale hR (hs.mono fun _ h => h.1)
      (span j q hN sel R hR (hs.mono fun _ h => h.1)) τ Γ hdet zero

#print axioms slotExactGaloisWitness
end Q484.MixedSlots
