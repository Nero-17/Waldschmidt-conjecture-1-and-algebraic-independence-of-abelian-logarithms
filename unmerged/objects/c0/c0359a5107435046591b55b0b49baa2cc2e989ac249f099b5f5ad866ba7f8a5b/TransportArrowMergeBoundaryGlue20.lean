import Q484.CrystalFull.TransportArrowMergeClass20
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
include hab in
theorem arrowMergeBoundaryGlue20
    (x x' : Ω[B⁄R]) (y y' : Ω[C⁄R]) (z z' : T)
    (i s s' : B) (j t t' : C) (w w' : Ω[A⁄R])
    (diff : ((x',y'),z') - ((x,y),z) = kahlerTotalD R B C T (i,j))
    (st : algebraMap B T s - algebraMap C T t = z)
    (wx : Ωm A B w = x - D R B s) (wy : Ωm A C w = y - D R C t)
    (st' : algebraMap B T s' - algebraMap C T t' = z')
    (ex : Ωm A B w' = x' - D R B s') (ey : Ωm A C w' = y' - D R C t') :
    ∃! f : A, algebraMap A B f = i + s - s' ∧ algebraMap A C f = j + t - t' ∧
      w' - w = D R A f := by
  have hx : x' - x = D R B i := congrArg (fun u => u.1.1) diff
  have hy : y' - y = D R C j := congrArg (fun u => u.1.2) diff
  have hz : z' - z = algebraMap B T i - algebraMap C T j := congrArg Prod.snd diff
  obtain ⟨f,⟨fs,ft⟩,uniq⟩ := cech_glue a b hab (IsScalarTower.toAlgHom A B T)
    (IsScalarTower.toAlgHom A C T) (i+s-s') (j+t-t') (by
      change algebraMap B T (i+s-s') = algebraMap C T (j+t-t')
      rw [map_sub,map_add,map_sub,map_add,sub_eq_iff_eq_add.mp st,sub_eq_iff_eq_add.mp st',
        sub_eq_iff_eq_add.mp hz.symm]
      abel)
  refine ⟨f,⟨fs,ft,?_⟩,fun g hg => uniq g ⟨hg.1,hg.2.1⟩⟩
  apply (kahler_local_cech R a b hab (D' := T) (Ωm A B (w'-w)) (Ωm A C (w'-w))
    (forms_square R A B C T (w'-w))).unique
  · exact ⟨rfl,rfl⟩
  · rw [KaehlerDifferential.map_D,KaehlerDifferential.map_D,fs,ft]
    simp only [map_sub,map_add,wx,wy,ex,ey,← hx,← hy]
    constructor <;> abel
#print axioms arrowMergeBoundaryGlue20
end Q484.Crystal

