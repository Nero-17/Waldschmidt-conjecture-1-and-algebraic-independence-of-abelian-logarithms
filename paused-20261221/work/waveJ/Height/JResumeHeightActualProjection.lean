import JResumeHeightJoint
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Q484.Height.SegreChart Q484.AddChange
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

noncomputable def resumeTransport {X Y S Z : Scheme.{0}}
    {f f' : X ⟶ S} {g g' : Y ⟶ S} (h : f = f') (k : g = g')
    (e : Z ≅ pullback f' g') : Z ≅ pullback f g := by
  subst f'
  subst g'
  exact e

private theorem resumeTransport_fst {X Y S Z : Scheme.{0}}
    {f f' : X ⟶ S} {g g' : Y ⟶ S} (h : f = f') (k : g = g')
    (e : Z ≅ pullback f' g') :
    (resumeTransport h k e).hom ≫ pullback.fst f g = e.hom ≫ pullback.fst f' g' := by
  subst f'
  subst g'
  rfl

theorem resumeProjection_fst (K : Type) [Field K] {n : ℕ}
    (p : space (Fin n) K ⟶ Spec (.of K))
    (base : ∀ i : Fin n, (U K i).ι ≫ p = nativeSourceBase K i)
    (ij : Fin n × Fin n) :
    (resumeTransport (base ij.1) (base ij.2) (nativeSourceIso K ij.1 ij.2)).hom ≫
      jaaPairMap p p (U K ij.1) (U K ij.2) ≫ pullback.fst p p =
    Spec.map (CommRingCat.ofHom
      (rename (R := K) (Sum.inl : {i : Fin n // i ≠ ij.1} →
        {i : Fin n // i ≠ ij.1} ⊕ {j : Fin n // j ≠ ij.2})).toRingHom) ≫
      (jaaAffineIso K ij.1).inv ≫ (U K ij.1).ι := by
  rw [jaaPairMap_fst, ← Category.assoc, resumeTransport_fst,
    ← nativeSourceIso_fst]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

private theorem resumeTransport_snd {X Y S Z : Scheme.{0}}
    {f f' : X ⟶ S} {g g' : Y ⟶ S} (h : f = f') (k : g = g')
    (e : Z ≅ pullback f' g') :
    (resumeTransport h k e).hom ≫ pullback.snd f g = e.hom ≫ pullback.snd f' g' := by
  subst f'
  subst g'
  rfl

theorem resumeProjection_snd (K : Type) [Field K] {n : ℕ}
    (p : space (Fin n) K ⟶ Spec (.of K))
    (base : ∀ i : Fin n, (U K i).ι ≫ p = nativeSourceBase K i)
    (ij : Fin n × Fin n) :
    (resumeTransport (base ij.1) (base ij.2) (nativeSourceIso K ij.1 ij.2)).hom ≫
      jaaPairMap p p (U K ij.1) (U K ij.2) ≫ pullback.snd p p =
    Spec.map (CommRingCat.ofHom
      (rename (R := K) (Sum.inr : {i : Fin n // i ≠ ij.2} →
        {i : Fin n // i ≠ ij.1} ⊕ {j : Fin n // j ≠ ij.2})).toRingHom) ≫
      (jaaAffineIso K ij.2).inv ≫ (U K ij.2).ι := by
  rw [jaaPairMap_snd, ← Category.assoc, resumeTransport_snd,
    ← nativeSourceIso_snd]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

end Q484.Projection.ProjectiveChart
