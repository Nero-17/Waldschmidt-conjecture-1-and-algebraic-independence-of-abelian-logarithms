import Q484.HeightFull.ChosenPsiEval
import Q484.HeightComplex.TaylorEmbedded
import Q484.FourierCut.Polynomial

namespace Q484.HeightGrid
open Q484.Mixed Q484.Crystal Q484.Height Q484.FourierCut MvPolynomial Filter Topology
open scoped Classical
noncomputable section
variable {F A T I J : Type} [Field F] [Fintype A] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I)
    (W : Col I J → A → MvPolynomial A F) (x : A → F)
    (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial A F)
    (index : ∀ h, T → Fin h → MarkParam I J)

theorem chosenPsiHolo (c : I → F) (cut : ℕ) (k : Fin d → ℕ)
    (φ : F →+* ℂ) (z : MarkParam I J → ℂ)
    (b : (Fin d → ℂ) → A → ℂ) (v : Fin d → Fin d → ℂ) (p : Fin d → ℂ)
    (hx : ∀ j, φ (x j) = b p j)
    (ha : ∀ j, AnalyticAt ℂ (fun w => b w j) p)
    (hd : ∀ (w : Fin d → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => b (p + ∑ i, (a • w) i • v i) j)
        (∑ i, w i * ∑ s, shearMatrix row col z s (e i) *
          eval (b (p + ∑ l, (t • w) l • v l)) (MvPolynomial.map φ (W s j))) t) :
    let ψ := eval₂Hom φ z
    ψ (jetCut ((chosenPsiSeries e row col W x terms q index k).layer c) cut) =
      holoMultiDeriv v k (fun y => eval (b y)
        (MvPolynomial.map ψ (chosenPsiCut terms q index c cut))) p /
      (∏ j, ((k j).factorial : ℂ)) := by
  intro ψ
  rw [chosenPsiCut_apply]
  let D := fun i j => ∑ s, C (shearMatrix row col z s (e i)) * MvPolynomial.map φ (W s j)
  let P := MvPolynomial.map ψ (chosenPsiCut terms q index c cut)
  have hid (a : MvPolynomial A ℂ) : MvPolynomial.map (RingHom.id ℂ) a = a := by
    induction a using MvPolynomial.induction_on with
    | C => simp
    | add _ _ h g => simp [h,g]
    | mul_X _ _ h => simp [h]
  have hD : ∀ (w : Fin d → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => b (p + ∑ i, (a • w) i • v i) j)
        (∑ i, w i * eval (b (p + ∑ l, (t • w) l • v l))
          (MvPolynomial.map (RingHom.id ℂ) (D i j))) t := by
    intro w j
    simpa only [hid,D,map_sum,map_mul,eval_C] using hd w j
  have h := taylorEmbeddedJet (RingHom.id ℂ) D (fun _ : Unit => P) b v p ha hD () k
  simp only [hid] at h
  have he : φ ∘ x = b p := funext hx
  rw [he]
  exact h.symm

#print axioms chosenPsiHolo
end
end Q484.HeightGrid
