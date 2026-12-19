import Q484.HeightFull.SigmaExtension

namespace Q484.HeightFull
open Q484.Height
variable {A B C L : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Field L]
noncomputable def markedPullSigma (D : SigmaExtension A L) (f : B →+ A) :
    SigmaExtension B L where
  μ a b c := D.μ (f a) (f b) (f c)
  zero a b := by rw [map_zero]; exact D.zero _ _
  axis a b := by rw [map_zero]; exact D.axis _ _
  symm a b c := D.symm _ _ _
  assoc a b c t := by simp only [map_add]; exact D.assoc _ _ _ _
  square a b x y := by simp only [map_add]; exact D.square _ _ _ _

theorem markedPullSigma_eq (D : SigmaExtension A L) (f : A ≃+ B) (a b c : A) :
    (markedPullSigma D f.symm.toAddMonoidHom).μ (f a) (f b) (f c) = D.μ a b c := by
  change D.μ (f.symm (f a)) (f.symm (f b)) (f.symm (f c)) = _
  rw [f.symm_apply_apply,f.symm_apply_apply,f.symm_apply_apply]

#print axioms markedPullSigma
#print axioms markedPullSigma_eq
end Q484.HeightFull
