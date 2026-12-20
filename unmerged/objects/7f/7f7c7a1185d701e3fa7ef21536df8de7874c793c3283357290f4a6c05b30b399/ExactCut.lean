import Q484.MixedSlots.SampleCut
import Q484.MixedSlots.PolynomialH
import Q484.Tensor.Relabel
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

theorem slotExactCut (k : ℕ) (K : Matrix (Fin d) (Fin d) (MvPolynomial ι F))
    (e : (Fin (k+1) → Fin d) → F) (σ : F →+* ℂ) (D : Matrix (Fin d) (Fin d) ℂ)
    (T : Matrix (Fin d) (Fin d) (MvPolynomial θ ℚ))
    (w : (Fin (k+1) → Fin d) → ℂ)
    (f : MvPolynomial ι F) (a : ι → F) (c : (Fin (k+1) → Fin d) → ℚ)
    (b : ℂ) (ha : eval₂Hom σ (σ ∘ a) f ≠ 0) (hb : b ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ c (slotPolynomialSample (k+1) K e σ D z) =
      b * eval₂Hom σ z f)
    (v₁ v₂ : ι → ℂ) (hi : LinearIndependent ℂ ![slotPolynomialSample (k+1) K e σ D v₁, slotPolynomialSample (k+1) K e σ D v₂])
    (initial : Set ((Fin (k+1) → Fin d) → ℤ))
    {p : ℕ} {n m deg : ℕ → ℕ} (H : ℕ → Set ((Fin (k+1) → Fin d) → ℤ))
    (hn : Tendsto n atTop atTop) (scale : PaperScale m deg)
    (stop : ∀ᶠ r in atTop, SlotStoppedAt (k+1) T w p (n r) (deg r) (m r) initial (H r))
    (spec : ∀ᶠ r in atTop, ∀ z, slotPolynomialSample (k+1) K e σ D z ∈ equationSpace ℂ (H r))
    (budget : ∀ᶠ r in atTop, ∀ {N : ℕ} (S' : AddSubgroup ((Fin (k+1) → Fin d) → ZMod N)),
      let W := equationSpace ℚ (H r) ⊓ LinearMap.ker (rationalFunctional ℚ c)
      W ≠ ⊥ → deg r ≤ (S' ⊔ (MovingCompare.lattice W).toAddSubgroup.map (reduceIntegral N)).index →
        satisfies S' (deg r:ℝ) (1/2) W) :
    (∀ᶠ r in atTop, ¬ p ∣ m r ∧
      ∃ S : AddSubgroup ((Fin (k+1) → Fin d) → ZMod ((m r)^(k+1))), S.index = m r ∧
        (∀ [NeZero ((m r)^(k+1))] [Fintype S],
          sampledBounds w (m r) (k+1) ((m r)^(k+1)) S) ∧
        ∀ g : (Matrix (Fin d) (Fin d) (ZMod ((m r)^(k+1))))ˣ,
          satisfies (Q484.Tensor.relabelGroup g S) (deg r:ℝ) (1/2)
            (equationSpace ℚ (H r) ⊓ LinearMap.ker (rationalFunctional ℚ c))) ∧
    ∀ B : ℕ, ∀ t : ℝ,
    ∀ᶠ r in atTop,
      let W := equationSpace ℚ (H r) ⊓ LinearMap.ker (rationalFunctional ℚ c)
      ∀ z : ι → ℂ, ‖z‖ ≤ (m r:ℝ)^B →
        Metric.infDist (WithLp.toLp 2 (tensorAction (k+1) (D * K.map (eval₂Hom σ z))
          (fun w => eval₂Hom σ z (slotPolynomialH (k+1) K e f a w))) :
            EuclideanSpace ℂ (Fin (k+1) → Fin d)) (complexSpace W : Set _) ≤
          (2:ℝ)^(-(((m r:ℝ)*(deg r:ℝ)^(2*exponent d (k+1)))*smoothR (m r)^t)) := by
  constructor
  · filter_upwards [stop,budget,spec] with r hs pay h
    obtain ⟨_,_,hp,_,_,_,S,hindex,cond,lower⟩ := hs
    let W := equationSpace ℂ (H r)
    let pair : Fin 2 → W := ![⟨_,h v₁⟩,⟨_,h v₂⟩]
    have lin : LinearIndependent ℂ pair := by
      apply LinearIndependent.of_comp W.subtype
      convert hi using 1
      funext i
      fin_cases i <;> rfl
    have dim : 2 ≤ finrank ℂ W := by simpa using lin.fintype_card_le_finrank
    refine ⟨hp,S,hindex,cond,fun g => pay _ (cut_ne_bot _ c dim) ?_⟩
    apply lower (Q484.Tensor.tensorRelabel (k+1) g)
    apply rational_section_rank
    refine lt_of_le_not_ge inf_le_left ?_
    intro contra
    have he := (contra (h (σ ∘ a))).2
    change continuousRationalFunctional ℂ c (slotPolynomialSample (k+1) K e σ D (σ ∘ a)) = 0 at he
    exact (mul_ne_zero hb ha) ((read (σ ∘ a)).symm.trans he)
  · intro B t
    filter_upwards [spec,cutScale scale d (k+1) t,
      scale.m_top.eventually (cutDistance_eventually d (k+1))] with r h hscale hdist
    intro W z _
    apply le_trans _ hscale
    apply hdist (H r) c (z := tensorAction (k+1) (D * K.map (eval₂Hom σ z))
      (fun w => eval₂Hom σ z (slotPolynomialH (k+1) K e f a w)))
    · refine ⟨?_,slotPolynomialH_kernel (k+1) K e f a σ D z _ b ha read⟩
      rw [slotPolynomialH_complex]
      exact (equationSpace ℂ (H r)).smul_mem _ ((equationSpace ℂ (H r)).sub_mem
        (h z) ((equationSpace ℂ (H r)).smul_mem _ (h _)))
    · simp only [sub_self,norm_zero]
      positivity

#print axioms slotExactCut
end Q484.MixedSlots
