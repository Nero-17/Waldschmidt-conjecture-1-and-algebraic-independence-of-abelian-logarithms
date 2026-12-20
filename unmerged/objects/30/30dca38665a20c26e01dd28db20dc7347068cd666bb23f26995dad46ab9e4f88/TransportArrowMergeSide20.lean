import Q484.Crystal.CechLocal
namespace Q484.Crystal
universe u
variable {A B C T : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing T]
  [Algebra A B] [Algebra A C] [Algebra A T]
  (a b : A) (hab : IsCoprime a b)
  [IsLocalization.Away a B] [IsLocalization.Away b C] [IsLocalization.Away (a*b) T]
  (l : B →ₐ[A] T) (r : C →ₐ[A] T)
include hab in
theorem arrowMergeSide20 (x s : B) (y t : C)
    (tri : l x - r y = l s - r t) :
    ∃ z : A, algebraMap A B z = x - s ∧ algebraMap A C z = y - t ∧
      ∀ (s' : B) (t' : C) (f z' : A),
        algebraMap A B f = s'-s → algebraMap A C f = t'-t →
        algebraMap A B z' = x-s' → algebraMap A C z' = y-t' → z' = z-f := by
  obtain ⟨z,⟨hx,hy⟩,uniq⟩ := cech_glue a b hab l r (x-s) (y-t) (by
    rw [map_sub,map_sub,sub_eq_iff_eq_add.mp tri]
    abel)
  refine ⟨z,hx,hy,?_⟩
  intro s' t' f z' fs ft x' y'
  apply eq_sub_iff_add_eq.mpr
  apply uniq
  rw [map_add,map_add,fs,ft,x',y']
  constructor <;> abel
#print axioms arrowMergeSide20
end Q484.Crystal
