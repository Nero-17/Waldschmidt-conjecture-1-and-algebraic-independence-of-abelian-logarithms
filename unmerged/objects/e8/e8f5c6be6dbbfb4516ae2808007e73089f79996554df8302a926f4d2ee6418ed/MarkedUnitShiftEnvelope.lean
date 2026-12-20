import Q484.HeightFull.AbscissaTranslate
import Q484.HeightFull.MarkedUnitMapWindow
namespace Q484.HeightFull
open Q484.Height.MarkedUnit Q484.Local Q484.AddChange
open scoped Classical
variable {B E F : Type} [AddCommGroup B] [AddCommGroup E] [Field F] [NumberField F]

theorem markedShiftEnvelope (j : B →+ E) (hj : Function.Injective j)
    (q : B) (t : Fin 3 → B) (P : E) (R : B) (X : E → F)
    (H : B → ℝ) (h : E → ℝ) (base : ∀ z, h (j z) = H z)
    (nonneg : ∀ z, 0 ≤ h z) (scale : ∀ (n : ℕ) z, h (n • z) = (n : ℝ)^2 * h z)
    (parallelogram : ∀ x y, h (x+y) + h (x-y) = 2*h x + 2*h y)
    (C : ℝ) (comparison : ∀ z, affineHeight (fun _ : Unit => X z) ≤ 2*h z+C)
    {N m : ℕ} (hn : 0 < N) (hm : m ≤ N) (eq : N • P = m • j R) :
    jointEnvelope (fun z => ∃ w ∈ slopeWindow (j q) (j ∘ t), X (P+w) = z)
      ((slopeWindow q t).card * (4*H R + 4*(∑ w ∈ slopeWindow q t, H w)+C)) := by
  have henv := abscissaTranslate h nonneg scale parallelogram
    (slopeWindow (j q) (j ∘ t)) (fun w => X (P+w)) hn hm eq
    (fun w _ => comparison (P+w))
  have he : slopeWindow (j q) (j ∘ t) = (slopeWindow q t).image j := by
    apply Finset.coe_injective
    rw [Finset.coe_image,image_slopeWindow]
  have card := congrArg Finset.card he
  rw [Finset.card_image_of_injective _ hj] at card
  have sum : ∑ w ∈ slopeWindow (j q) (j ∘ t), h w = ∑ w ∈ slopeWindow q t, H w := by
    rw [he,Finset.sum_image hj.injOn]
    exact Finset.sum_congr rfl (fun w _ => base w)
  rw [card,sum,base] at henv
  exact henv

#print axioms markedShiftEnvelope
end Q484.HeightFull
