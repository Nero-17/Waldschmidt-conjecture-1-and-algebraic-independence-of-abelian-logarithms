import Q484.HeightFull.ChosenPsiHolo

namespace Q484.HeightGrid
open Q484.Mixed Q484.Crystal Q484.Height Q484.FourierCut MvPolynomial Filter Topology Matrix
open scoped Classical
noncomputable section
variable {F A T I J : Type} [Field F] [Fintype A] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I)

theorem chosenShearDerivativeSum (z : MarkParam I J → ℂ) (w : Fin d → ℂ)
    (a : Col I J → ℂ) :
    (∑ i, w i * ∑ s, shearMatrix row col z s (e i) * a s) =
    ∑ s, (shearMatrix row col z *ᵥ (w ∘ e.symm)) s * a s := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  ring

theorem chosenPsiHoloShear (W : Col I J → A → MvPolynomial A F) (x : A → F)
    (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial A F)
    (index : ∀ h, T → Fin h → MarkParam I J)
    (c : I → F) (cut : ℕ) (k : Fin d → ℕ)
    (φ : F →+* ℂ) (z : MarkParam I J → ℂ)
    (b : (Fin d → ℂ) → A → ℂ) (v : Fin d → Fin d → ℂ) (p : Fin d → ℂ)
    (hx : ∀ j, φ (x j) = b p j)
    (ha : ∀ j, AnalyticAt ℂ (fun w => b w j) p)
    (hd : ∀ (w : Fin d → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => b (p + ∑ i, (a • w) i • v i) j)
        (∑ s, (shearMatrix row col z *ᵥ (w ∘ e.symm)) s *
          eval (b (p + ∑ l, (t • w) l • v l)) (MvPolynomial.map φ (W s j))) t) :
    let ψ := eval₂Hom φ z
    ψ (jetCut ((chosenPsiSeries e row col W x terms q index k).layer c) cut) =
      holoMultiDeriv v k (fun y => eval (b y)
        (MvPolynomial.map ψ (chosenPsiCut terms q index c cut))) p /
      (∏ j, ((k j).factorial : ℂ)) := by
  apply chosenPsiHolo e row col W x terms q index c cut k φ z b v p hx ha
  intro w j
  filter_upwards [hd w j] with t ht
  rw [chosenShearDerivativeSum e row col z w
    (fun s => eval (b (p + ∑ l, (t • w) l • v l)) (MvPolynomial.map φ (W s j)))]
  exact ht

#print axioms chosenPsiHoloShear
end
end Q484.HeightGrid
