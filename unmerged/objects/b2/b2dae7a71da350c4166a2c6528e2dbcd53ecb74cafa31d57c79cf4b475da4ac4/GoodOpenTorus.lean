import Q484.HeightFull.TorusChange

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Height.IntegralTorus

set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem torusRing_ext {R J A : Type} [CommRing R] [CommRing A]
    (f g : torusRing R J →+* A)
    (h : ∀ r, f (algebraMap R _ r) = g (algebraMap R _ r))
    (hv : ∀ j, f (torusVariable (j,true)) = g (torusVariable (j,true))) : f = g := by
  let _ := (f.comp (algebraMap R _)).toAlgebra
  let a : torusRing R J →ₐ[R] A := { f with commutes' := fun _ => rfl }
  let b : torusRing R J →ₐ[R] A := { g with commutes' := fun r => (h r).symm }
  suffices a = b from congrArg AlgHom.toRingHom this
  apply (torusRepresentable (K := R) («ι» := J) (L := A)).symm.injective
  funext j
  exact Units.ext (hv j)

variable (R O J : Type) [CommRing R] [CommRing O] [Algebra R O]

theorem torusScalar_pushout :
    IsPushout (CommRingCat.ofHom (algebraMap R (torusRing R J)))
      (CommRingCat.ofHom (algebraMap R O)) (CommRingCat.ofHom (torusScalar R O J))
      (CommRingCat.ofHom (algebraMap O (torusRing O J))) := by
  let f := CommRingCat.ofHom (algebraMap R (torusRing R J))
  let g := CommRingCat.ofHom (algebraMap R O)
  let l := CommRingCat.ofHom (torusScalar R O J)
  let r := CommRingCat.ofHom (algebraMap O (torusRing O J))
  have w : f ≫ l = g ≫ r := CommRingCat.hom_ext (RingHom.ext (scalar_comm R O J))
  let d := fun s : PushoutCocone f g =>
    let _ := s.inl.hom.toAlgebra
    let _ := s.inr.hom.toAlgebra
    let _ := (s.inl.hom.comp (algebraMap R _)).toAlgebra
    let a : torusRing R J →ₐ[R] s.pt := { s.inl.hom with commutes' := fun _ => rfl }
    CommRingCat.ofHom (torusPoint (K := O) (torusCoordinates a)).toRingHom
  have dc (s : PushoutCocone f g) (x : O) :
      (d s).hom (algebraMap O _ x) = s.inr.hom x := by
    let _ := s.inr.hom.toAlgebra
    let _ := (s.inl.hom.comp (algebraMap R _)).toAlgebra
    let a : torusRing R J →ₐ[R] s.pt := { s.inl.hom with commutes' := fun _ => rfl }
    exact (torusPoint (K := O) (torusCoordinates a)).commutes x
  have dv (s : PushoutCocone f g) (j : J) :
      (d s).hom (torusVariable (j,true)) = s.inl.hom (torusVariable (j,true)) := by
    let _ := s.inr.hom.toAlgebra
    let _ := (s.inl.hom.comp (algebraMap R _)).toAlgebra
    let a : torusRing R J →ₐ[R] s.pt := { s.inl.hom with commutes' := fun _ => rfl }
    exact torusPoint_var (K := O) (torusCoordinates a) (j,true)
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk w d ?_ ?_ ?_)
  · intro s
    apply CommRingCat.hom_ext
    apply torusRing_ext
    · intro x
      change (d s).hom (torusScalar R O J (algebraMap R _ x)) = _
      rw [scalar_comm, dc]
      exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) x).symm
    · intro j
      change (d s).hom (torusScalar R O J (torusVariable (j,true))) = _
      rw [scalar_var, dv]
  · exact fun s => CommRingCat.hom_ext (RingHom.ext (dc s))
  · intro s m hm hn
    apply CommRingCat.hom_ext
    apply torusRing_ext
    · intro x
      rw [dc]
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hn) x
    · intro j
      rw [dv, ← scalar_var R O J]
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hm) (torusVariable (j,true))

noncomputable def torusBaseChangeIso : schemeTorus O J ≅
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R O)))).obj (schemeTorus R J) :=
  Over.isoMk (isPullback_SpecMap_of_isPushout _ _ _ _ (torusScalar_pushout R O J)).isoPullback
    (by simp [schemeTorus])

theorem torusBaseChangeIso_hom : (torusBaseChangeIso R O J).hom = torusLift R O J := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp [torusBaseChangeIso, torusLift, schemeTorus]
  · exact (Over.w _).trans (Over.w _).symm

end Q484.Height.IntegralTorus
