import JResumeHeightActualProjection
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Q484.Height.SegreChart Q484.AddChange
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable (K : Type) [Field K] {n : ℕ}
    (p : space (Fin n) K ⟶ Spec (.of K))
    (base : ∀ i : Fin n, (U K i).ι ≫ p = nativeSourceBase K i)
    (ij : Fin n × Fin n)

noncomputable def actualProductChart :=
  (jaaPairIso p p (U K ij.1) (U K ij.2)).symm ≪≫
    (resumeTransport (base ij.1) (base ij.2) (nativeSourceIso K ij.1 ij.2)).symm

theorem actualProductChart_fst :
    (actualProductChart K p base ij).hom ≫
      Spec.map (CommRingCat.ofHom
        (rename (R := K) (Sum.inl : {i : Fin n // i ≠ ij.1} →
          {i : Fin n // i ≠ ij.1} ⊕ {j : Fin n // j ≠ ij.2})).toRingHom) ≫
      (jaaAffineIso K ij.1).inv ≫ (U K ij.1).ι =
    (jaaPairOpen p p (U K ij.1) (U K ij.2)).ι ≫ pullback.fst p p := by
  rw [← resumeProjection_fst K p base ij]
  unfold actualProductChart
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← jaaPairIso_fac, Category.assoc, Iso.inv_hom_id_assoc]

theorem actualProductChart_snd :
    (actualProductChart K p base ij).hom ≫
      Spec.map (CommRingCat.ofHom
        (rename (R := K) (Sum.inr : {i : Fin n // i ≠ ij.2} →
          {i : Fin n // i ≠ ij.1} ⊕ {j : Fin n // j ≠ ij.2})).toRingHom) ≫
      (jaaAffineIso K ij.2).inv ≫ (U K ij.2).ι =
    (jaaPairOpen p p (U K ij.1) (U K ij.2)).ι ≫ pullback.snd p p := by
  rw [← resumeProjection_snd K p base ij]
  unfold actualProductChart
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← jaaPairIso_fac, Category.assoc, Iso.inv_hom_id_assoc]

end Q484.Projection.ProjectiveChart
