import Q484.HeightFull.AbscissaCanonical
import Q484.HeightFull.AbscissaSingle
import Q484.AddChange.Union

namespace Q484.HeightFull
open Q484.Local Q484.AddChange

theorem abscissaTranslate {G F : Type*} [AddCommGroup G] [Field F] [NumberField F]
    (H : G → ℝ) (nonneg : ∀ x, 0 ≤ H x)
    (scale : ∀ (n : ℕ) x, H (n • x) = (n : ℝ)^2 * H x)
    (parallelogram : ∀ x y, H (x+y) + H (x-y) = 2*H x + 2*H y)
    {P R : G} (T : Finset G) (x : G → F) {N j : ℕ} {C : ℝ}
    (hN : 0 < N) (hj : j ≤ N) (rel : N • P = j • R)
    (hx : ∀ w ∈ T, affineHeight (fun _ : Unit => x w) ≤ 2*H (P+w)+C) :
    jointEnvelope (fun z => ∃ w ∈ T, x w = z)
      ((T.card : ℝ) * (4*H R + 4*(∑ w ∈ T, H w)+C)) := by
  classical
  have h : ∀ w : ↥T, jointEnvelope (fun z => x w = z)
      (4*H R + 4*(∑ v ∈ T, H v)+C) := by
    intro w
    have hp := (abscissaCanonical H nonneg scale parallelogram w.val hN hj rel).2.1
    have ht := Finset.single_le_sum (f := H) (fun v _ => nonneg v) w.property
    apply abscissaSingle
    linarith only [hx w.val w.property, hp, ht]
  refine (jointEnvelope_union (family := fun w : ↥T => fun z => x w = z) h Finset.univ).mono ?_ ?_
  · rintro z ⟨w,hw,he⟩
    exact ⟨⟨w,hw⟩, Finset.mem_univ _, he⟩
  · simp

#print axioms abscissaTranslate
end Q484.HeightFull
