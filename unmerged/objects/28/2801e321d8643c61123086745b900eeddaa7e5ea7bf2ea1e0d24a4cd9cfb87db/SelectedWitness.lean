import Q484.MixedSlots.Comparison
import Q484.OneEquation.CutBudget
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

theorem slotSelectedWitness (k : ℕ) (K : Matrix (Fin d) (Fin d) (MvPolynomial ι F))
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
    {p h dim : ℕ} {j q m : ℕ → ℕ} {P : ℕ → Finset ℕ} {i₀ : Fin (k+1) → Fin d}
    (hd : dim = d^(k+1)) (hh : 0 < h)
    (hn : Tendsto (fun r => stageSize dim (level h dim r) (j r)) atTop atTop)
    (sel : ∀ᶠ r in atTop, DenseSelectedAt i₀ w
      initial (k+1) p h dim r (j r) (q r) (P r))
    (scale : PaperScale m (fun r => Q484.Scales.degree h r (j r)))
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop)
    (stop : ∀ᶠ r in atTop, SlotStoppedAt (k+1) T w p (stageSize dim (level h dim (R r)) (j (R r)))
      (Q484.Scales.degree h (R r) (j (R r))) (m (R r)) initial (Q484.General.stageSystem w
        initial dim (level h dim) (cutoff h) (R r) (j (R r))))
    (τ : F →+* L) (Γ : ι → L) (hdet : (K.map (eval₂Hom τ Γ)).det = 1)
    (zero : eval₂Hom τ Γ f = 0) :
    ∃ A : (Fin (k+1) → Fin d) → MvPolynomial ι F,
      (fun w => eval₂Hom τ Γ (A w)) = τ ∘ e ∧
      ∀ (B : ℕ) (t : ℝ), ∃ᶠ r in atTop, ¬ p ∣ m r ∧
        ∃ S : AddSubgroup ((Fin (k+1) → Fin d) → ZMod ((m r)^(k+1))), S.index = m r ∧
          (∀ [NeZero ((m r)^(k+1))] [Fintype S],
            sampledBounds w (m r) (k+1) ((m r)^(k+1)) S) ∧
          GridTest (k+1) K σ D A (m r) (Q484.Scales.degree h r (j r)) B t S := by
  have pay := cutBudget hd (Nat.succ_pos k) hh c sel
  obtain ⟨A,hA,test⟩ := slotComparisonWitness k K e σ D T w C s orbit f hf c b hb read
    v₁ v₂ hi initial (fun r => Q484.General.stageSystem w initial
      dim (level h dim) (cutoff h) (R r) (j (R r))) (hn.comp hR) (scale.comp hR) stop
      (hR.eventually pay) τ Γ hdet zero
  refine ⟨A,hA,?_⟩
  intro B t he
  obtain ⟨r,h₁,h₂⟩ := ((test B t).and (hR.eventually he)).exists
  exact h₂ h₁

#print axioms slotSelectedWitness
end Q484.MixedSlots
