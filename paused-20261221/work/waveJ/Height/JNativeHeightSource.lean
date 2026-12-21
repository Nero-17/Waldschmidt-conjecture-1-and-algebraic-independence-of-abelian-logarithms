import JAAHeightAffine
import JAAHeightTensor

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Q484.Height.SegreChart

namespace Q484.Projection.ProjectiveChart
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false

private def nativePairIso {X Y X' Y' S : Scheme}
    {f : X ⟶ S} {g : Y ⟶ S} {f' : X' ⟶ S} {g' : Y' ⟶ S}
    (e : X ≅ X') (d : Y ≅ Y') (h : e.hom ≫ f' = f) (k : d.hom ≫ g' = g) :
    pullback f' g' ≅ pullback f g where
  hom := pullback.lift (pullback.fst f' g' ≫ e.inv) (pullback.snd f' g' ≫ d.inv) (by
    have he : e.inv ≫ f = f' := by rw [← h, Iso.inv_hom_id_assoc]
    have hd : d.inv ≫ g = g' := by rw [← k, Iso.inv_hom_id_assoc]
    rw [Category.assoc, Category.assoc, he, hd, pullback.condition])
  inv := pullback.lift (pullback.fst f g ≫ e.hom) (pullback.snd f g ≫ d.hom) (by
    rw [Category.assoc, Category.assoc, h, k, pullback.condition])
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

variable {I J : Type} (K : Type) [Field K] (a : I) (b : J)

def nativeSourceBase : (U K a : Scheme) ⟶ Spec (.of K) :=
  (standardChartIso K a).hom ≫ Spec.map (CommRingCat.ofHom
    ((algebraMap ↥(grading I K 0) (chartRing K a)).comp (constants I K)))

def nativeSourceIso :
    Spec (.of (MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K)) ≅
      pullback (nativeSourceBase K a) (nativeSourceBase K b) :=
  pivotPullbackIso K a b ≪≫
    nativePairIso (jaaAffineIso K a) (jaaAffineIso K b)
      (jaaAffineIso_over K a) (jaaAffineIso_over K b)

theorem nativeSourceIso_fst :
    (nativeSourceIso K a b).hom ≫ pullback.fst _ _ ≫ (jaaAffineIso K a).hom =
      Spec.map (CommRingCat.ofHom
        (rename (R := K) (Sum.inl : {i : I // i ≠ a} →
          {i : I // i ≠ a} ⊕ {j : J // j ≠ b})).toRingHom) := by
  simp only [nativeSourceIso, Iso.trans_hom, nativePairIso, Category.assoc,
    pullback.lift_fst_assoc, Iso.inv_hom_id, Category.comp_id]
  exact pivotPullbackIso_fst K a b

theorem nativeSourceIso_snd :
    (nativeSourceIso K a b).hom ≫ pullback.snd _ _ ≫ (jaaAffineIso K b).hom =
      Spec.map (CommRingCat.ofHom
        (rename (R := K) (Sum.inr : {j : J // j ≠ b} →
          {i : I // i ≠ a} ⊕ {j : J // j ≠ b})).toRingHom) := by
  simp only [nativeSourceIso, Iso.trans_hom, nativePairIso, Category.assoc,
    pullback.lift_snd_assoc, Iso.inv_hom_id, Category.comp_id]
  exact pivotPullbackIso_snd K a b

end
end Q484.Projection.ProjectiveChart
