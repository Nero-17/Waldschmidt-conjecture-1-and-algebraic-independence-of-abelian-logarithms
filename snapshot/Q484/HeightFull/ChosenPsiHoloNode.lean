import Q484.HeightFull.ChosenPsiHolo
import Q484.HeightFull.ChosenPsiRetained
namespace Q484.HeightGrid
open Q484.Mixed Q484.Crystal Q484.Height Q484.FourierCut MvPolynomial Filter Topology
open scoped Classical
set_option maxHeartbeats 2400000
theorem chosenPsiHoloNode {F A T I J : Type} [Field F] [Fintype A] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I)
    (W : Col I J → A → MvPolynomial A F) (x : A → F)
    (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial A F)
    (index : ∀ h, T → Fin h → MarkParam I J)
    (c : I → F) (cut : ℕ) (k : Fin d → ℕ)
    (φ : F →+* ℂ) (node : MarkParam I J → F)
    (b : (Fin d → ℂ) → A → ℂ) (v : Fin d → Fin d → ℂ) (p : Fin d → ℂ)
    (hx : ∀ j, φ (x j) = b p j)
    (ha : ∀ j, AnalyticAt ℂ (fun w => b w j) p)
    (hd : ∀ (w : Fin d → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => b (p + ∑ i, (a • w) i • v i) j)
        (∑ i, w i * ∑ s, shearMatrix row col (φ ∘ node) s (e i) *
          eval (b (p + ∑ l, (t • w) l • v l)) (MvPolynomial.map φ (W s j))) t) :
    φ (eval node (jetCut ((chosenPsiSeries e row col W x terms q index k).layer c) cut)) =
      holoMultiDeriv v k (conjugatePolynomial φ
        (MvPolynomial.map (eval node) (chosenPsiCut terms q index c cut)) b) p /
      (∏ j, ((k j).factorial : ℂ)) := by
  have h := chosenPsiHolo e row col W x terms q index c cut k φ (φ ∘ node) b v p hx ha hd
  have he : eval₂Hom φ (φ ∘ node) = φ.comp (eval node) := by
    ext <;> simp
  dsimp only at h
  rw [he] at h
  have hm (a : MvPolynomial A (MvPolynomial (MarkParam I J) F)) :
      MvPolynomial.map (φ.comp (eval node)) a = MvPolynomial.map φ (MvPolynomial.map (eval node) a) := by
    induction a using MvPolynomial.induction_on with
    | C => simp
    | add _ _ h₁ h₂ => simp [h₁,h₂]
    | mul_X _ _ h₁ => simp [h₁]
  simp only [hm] at h
  exact h
#print axioms chosenPsiHoloNode
end Q484.HeightGrid

