import Q484.MixedSlots.SelectedCut
import Q484.OneEquation.Comparison
import Q484.CompareFull.Four
open Q484.Main
namespace Q484.MixedSlots
open Q484.OneEquation
open Q484.General Q484.Stopping Q484.Criterion Q484.Readout Q484.NodeVary
open Q484.Scales Q484.MovingCompare Q484.Upper
open Filter Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {ι θ F : Type} [Fintype θ] [DecidableEq θ] [Fintype ι] [DecidableEq ι]
  [Field F] {d : ℕ}

variable {L : Type} [Field L]

theorem slotComparisonWitness (k : ℕ) (K : Matrix (Fin d) (Fin d) (MvPolynomial ι F))
    (e : (Fin (k+1) → Fin d) → F) (σ : F →+* ℂ) (D : Matrix (Fin d) (Fin d) ℂ)
    (T : Matrix (Fin d) (Fin d) (MvPolynomial θ ℚ))
    (w : (Fin (k+1) → Fin d) → ℂ) (C : ℝ) (s : ℕ)
    (orbit : ∀ z, ∃ u : θ → ℂ, slotPolynomialSample (k+1) K e σ D z =
      (tensorMatrix (k+1) (T.map (eval₂Hom (Rat.castHom ℂ) u))).mulVec w ∧ ‖u‖ ≤ C*(1+‖z‖)^s)
    (f : MvPolynomial ι F) (hf : f ≠ 0) (c : (Fin (k+1) → Fin d) → ℚ)
    (b : ℂ) (hb : b ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ c (slotPolynomialSample (k+1) K e σ D z) =
      b * eval₂Hom σ z f)
    (v₁ v₂ : ι → ℂ) (hi : LinearIndependent ℂ ![slotPolynomialSample (k+1) K e σ D v₁, slotPolynomialSample (k+1) K e σ D v₂])
    (initial : Set ((Fin (k+1) → Fin d) → ℤ))
    {p : ℕ} {n m deg : ℕ → ℕ} (H : ℕ → Set ((Fin (k+1) → Fin d) → ℤ))
    (hn : Tendsto n atTop atTop) (scale : PaperScale m deg)
    (stop : ∀ᶠ r in atTop, SlotStoppedAt (k+1) T w p (n r) (deg r) (m r) initial (H r))
    (budget : ∀ᶠ r in atTop, ∀ {N : ℕ} (S' : AddSubgroup ((Fin (k+1) → Fin d) → ZMod N)),
      let W := equationSpace ℚ (H r) ⊓ LinearMap.ker (rationalFunctional ℚ c)
      W ≠ ⊥ → deg r ≤ (S' ⊔ (MovingCompare.lattice W).toAddSubgroup.map (reduceIntegral N)).index →
        satisfies S' (deg r:ℝ) (1/2) W)
    (τ : F →+* L) (Γ : ι → L) (hdet : (K.map (eval₂Hom τ Γ)).det = 1)
    (zero : eval₂Hom τ Γ f = 0) :
    ∃ A : (Fin (k+1) → Fin d) → MvPolynomial ι F,
      (fun w => eval₂Hom τ Γ (A w)) = τ ∘ e ∧
      ∀ (B : ℕ) (t : ℝ), ∀ᶠ r in atTop, ¬ p ∣ m r ∧
        ∃ S : AddSubgroup ((Fin (k+1) → Fin d) → ZMod ((m r)^(k+1))), S.index = m r ∧
          (∀ [NeZero ((m r)^(k+1))] [Fintype S],
            sampledBounds w (m r) (k+1) ((m r)^(k+1)) S) ∧
          GridTest (k+1) K σ D A (m r) (deg r) B t S := by
  obtain ⟨z,hz⟩ := integral_anchor_map σ f hf
  let a : ι → F := fun i => z i
  have ha : eval₂Hom σ (σ ∘ a) f ≠ 0 := by
    rw [complex_at]
    simpa [Function.comp_def,a] using hz
  obtain ⟨test,near⟩ := slotSelectedCut k K e σ D T w C s orbit f a c b ha hb read
    v₁ v₂ hi initial H hn scale stop budget
  refine ⟨slotPolynomialH (k+1) K e f a, slotPolynomialH_true (k+1) K e f a τ Γ hdet zero,?_⟩
  intro B t
  filter_upwards [test,near B t] with r ht hd
  obtain ⟨hp,S,hindex,cond,pay⟩ := ht
  exact ⟨hp,S,hindex,cond,fun g x hx => ⟨_,pay g,hd x hx⟩⟩

#print axioms slotComparisonWitness
end Q484.MixedSlots
