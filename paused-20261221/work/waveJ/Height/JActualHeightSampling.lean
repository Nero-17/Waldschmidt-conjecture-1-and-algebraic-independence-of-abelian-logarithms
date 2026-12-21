import Q484.Unnumbered20.ShortZero

namespace Q484.Height

/-- Q484, hp-K. The index maps select the two entries of each sampled pair. -/
def actualSamplingEquiv {R I J S : Type*} [CommRing R]
    (left right : J → I) (n : R) (q t χ : I → R) (g : J → R) :
    (R × (I → R × R) × (J → R) × S) ≃ (R × (I → R × R) × (J → R) × S) where
  toFun := fun ⟨x,v,z,s⟩ =>
    (x, fun i => ((v i).1 - n * x * q i, (v i).2 - n * x * t i),
      fun j => z j - χ (right j) * (v (left j)).1 +
        q (right j) * (v (left j)).2 - n * x * g j, s)
  invFun := fun ⟨x,w,u,s⟩ =>
    (x, fun i => ((w i).1 + n * x * q i, (w i).2 + n * x * t i),
      fun j => u j + χ (right j) * ((w (left j)).1 + n * x * q (left j)) -
        q (right j) * ((w (left j)).2 + n * x * t (left j)) + n * x * g j, s)
  left_inv := by
    rintro ⟨x,v,z,s⟩
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · funext i
      exact Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _)
    · funext j
      dsimp
      ring
  right_inv := by
    rintro ⟨x,w,u,s⟩
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · funext i
      exact Prod.ext (add_sub_cancel_right _ _) (add_sub_cancel_right _ _)
    · funext j
      dsimp
      ring

end Q484.Height
