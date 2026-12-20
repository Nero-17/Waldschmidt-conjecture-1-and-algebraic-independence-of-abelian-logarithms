import Q484.CrystalFull.TransportRefine
namespace Q484.Crystal
open KaehlerDifferential
universe u
variable (R : Type u) [CommRing R] {A B C T : Type u}
  [CommRing A] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra A B] [Algebra A C] [Algebra A T] [Algebra B T] [Algebra C T]
  [IsScalarTower R A B] [IsScalarTower R A C] [IsScalarTower R A T]
  [IsScalarTower R B T] [IsScalarTower R C T]
  [IsScalarTower A B T] [IsScalarTower A C T]
  (a b : A) (hab : IsCoprime a b)
  [IsLocalization.Away a B] [IsLocalization.Away b C]
  [IsLocalization.Away (a*b) T] [IsLocalization.Away (algebraMap A C a) T]
local notation "Ωm" => KaehlerDifferential.map R R
private theorem arrowSubSwap20 {M : Type*} [AddCommGroup M] {i j k l : M}
    (h : i-j = k-l) : i-k = j-l := by
  rw [sub_eq_iff_eq_add.mp h]
  abel
include hab in
theorem arrowMergeRow20 (x : Ω[B⁄R]) (y : Ω[C⁄R]) (z : T)
    (h : Ωm B T x - Ωm C T y = D R T z) :
    ∃ (s : B) (t : C) (w : Ω[A⁄R]),
      algebraMap B T s - algebraMap C T t = z ∧
      Ωm A B w = x - D R B s ∧ Ωm A C w = y - D R C t ∧
      ∀ (s' : B) (t' : C) (w' : Ω[A⁄R]),
      algebraMap B T s' - algebraMap C T t' = z →
      Ωm A B w' = x - D R B s' → Ωm A C w' = y - D R C t' →
      ∃! f : A, algebraMap A B f = s' - s ∧ algebraMap A C f = t' - t ∧
        w' = w - D R A f := by
  let l := IsScalarTower.toAlgHom A B T
  let r := IsScalarTower.toAlgHom A C T
  obtain ⟨s,t,st⟩ := cech_surjective a b hab l r z
  change algebraMap B T s - algebraMap C T t = z at st
  rw [← st,map_sub] at h
  obtain ⟨w,⟨wx,wy⟩,_⟩ := kahler_local_cech R a b hab
    (x - D R B s) (y - D R C t) (D' := T) (by
      rw [map_sub,map_sub,KaehlerDifferential.map_D,KaehlerDifferential.map_D]
      exact arrowSubSwap20 h)
  refine ⟨s,t,w,st,wx,wy,?_⟩
  intro s' t' w' st' ex ey
  obtain ⟨f,⟨fs,ft⟩,uniq⟩ := cech_glue a b hab l r (s'-s) (t'-t) (by
    change algebraMap B T (s'-s) = algebraMap C T (t'-t)
    rw [map_sub,map_sub]
    exact arrowSubSwap20 (st'.trans st.symm))
  refine ⟨f,⟨fs,ft,?_⟩,fun g hg => uniq g ⟨hg.1,hg.2.1⟩⟩
  apply (kahler_local_cech R a b hab (D' := T) (Ωm A B w') (Ωm A C w')
    (forms_square R A B C T w')).unique
  · exact ⟨rfl,rfl⟩
  · rw [map_sub,map_sub,KaehlerDifferential.map_D,KaehlerDifferential.map_D,fs,ft,wx,wy,ex,ey,
      map_sub,map_sub]
    constructor <;> abel
#print axioms arrowMergeRow20
end Q484.Crystal

