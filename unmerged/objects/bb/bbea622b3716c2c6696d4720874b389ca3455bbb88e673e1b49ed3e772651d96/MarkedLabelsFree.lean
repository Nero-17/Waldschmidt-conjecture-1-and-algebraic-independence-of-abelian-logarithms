import Q484.HeightFull.MarkedDeletion
namespace Q484.Height
open MarkedProjection
theorem markedLabelsFree {I : Type} {K : I → Type}
    {A G : Type*} [AddCommGroup A] [AddCommGroup G]
    (P : ∀ i, K i → A) (free : ∀ i, LinearIndependent ℤ (P i))
    (f : A →+ G) (inj : Function.Injective f) (lgP : ∀ i, K i → ℂ)
    (proj : ℂ →+ G) (h : ∀ i j, proj (lgP i j) = f (P i j)) :
    ∀ i, LinearIndependent ℤ (fun j => proj (marks lgP i j)) := by
  rintro (i|i)
  · change LinearIndependent ℤ (fun j => proj (lgP i j))
    simp only [h]
    exact (free i).map' f.toIntLinearMap (LinearMap.ker_eq_bot.mpr inj)
  · change LinearIndependent ℤ (fun j : Empty => proj (Empty.elim j))
    exact linearIndependent_empty_type
#print axioms markedLabelsFree
end Q484.Height
