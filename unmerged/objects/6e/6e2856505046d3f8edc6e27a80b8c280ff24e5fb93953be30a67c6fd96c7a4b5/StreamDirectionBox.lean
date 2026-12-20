import Q484.SingleCrystal.StreamDirectionPhysical
import Q484.JointCrystal.ManyBoxBasis
import Q484.CrystalFull.ManyGalois
namespace Q484.CompareFull
open Q484.JointCrystal Q484.CrystalFull Q484.Readout Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical NumberField
variable {K S I J : Type} [Field K] [NumberField K] {d D : ℕ}
    [Fintype S] [DecidableEq S] (h : Fin d ≃ Letter S)
    (lift : S × Fin 5 ↪ MarkParam I J) (r : ℕ)
    (p : MvPolynomial (Empty ⊕ Slots S) ℚ) (a : ManyNode S D)
open Q484.Smooth
theorem streamDirectionBox {L : ℕ} (hL : L ≤ D+1)
    (x : MarkParam I J → Fin L) (ψ : K →+* ℂ) (U : Frame ℂ) (g : Fin (2*r) → Fin d) :
    let y := streamDirectionSmallNode lift hL x
    globalFullTransform (fun _ : Fin (2*r) => manyBoxBasis h U (fun i => U * manyNodeMatrix ℂ y i))
      (fun w => ψ (eval (fun j => gridNode K (x j))
        ((streamDirectionGrid h lift r p a K).coeff w))) g =
      manyPhysicalJet r U (manyGridValue p) a y (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h g) := by
  intro y
  have ht := streamDirectionPhysical h lift r p a hL x ψ U
  dsimp only at ht
  have hm : manyPeriodBlock S U * manyJetBlock (manyNodeMatrix ℂ y) =
      leftFamily (fun i : Option S => i.elim U (fun j => U * manyNodeMatrix ℂ y j)) := by
    rw [manyPeriodBlock,manyJetBlock,← leftFamily_mul]
    apply congrArg leftFamily
    funext i
    cases i <;> simp
  rw [← ht,tensorCLM_apply]
  unfold globalFullTransform tensorOp
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h)
  intro w
  have e : h.symm ∘ Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h w = w := by
    funext i
    exact h.symm_apply_apply (w i)
  apply congrArg₂ (· * ·)
  · change _ = ∏ t, (manyPeriodBlock S U * manyJetBlock (manyNodeMatrix ℂ y)) (h (g t)) (h (w t))
    rw [hm]
    rfl

  · exact congrArg (fun i => ψ (eval (fun j => gridNode K (x j)) ((streamDirectionGrid h lift r p a K).coeff i))) e.symm

#print axioms streamDirectionBox
end Q484.CompareFull

