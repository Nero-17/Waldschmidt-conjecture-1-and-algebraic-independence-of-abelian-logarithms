import Q484.HeightFull.GoodOpenTorus
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

theorem descendStageProduct {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    (J : Type) {W : Scheme.{0}} (u : W ⟶ Spec (.of R)) :
    let β := Spec.map (CommRingCat.ofHom f)
    let v := (schemeTorus R J).hom
    let x := pullback.fst u v ≫ u
    ∃ (k : pullback β x ⟶ pullback β u) (q : pullback β x ⟶ (schemeTorus R' J).left),
      IsPullback k q (pullback.fst β u) (schemeTorus R' J).hom ∧
      k ≫ pullback.fst β u = pullback.fst β x ∧
      k ≫ pullback.snd β u = pullback.snd β x ≫ pullback.fst u v ∧
      ∀ d : pullback β x ⟶ pullback β x, d ≫ pullback.fst β x = pullback.fst β x →
        d ≫ pullback.snd β x ≫ pullback.fst u v = pullback.snd β x ≫ pullback.fst u v →
        d ≫ k = k := by
  intro β v x
  letI := f.toAlgebra
  let z := Spec.map (CommRingCat.ofHom (torusScalar R R' J))
  have hz : IsPullback z (schemeTorus R' J).hom v β :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (torusScalar_pushout R R' J)
  have h : pullback.fst β x ≫ β = (pullback.snd β x ≫ pullback.fst u v) ≫ u := by
    rw [pullback.condition,Category.assoc]
  let k := pullback.lift _ _ h
  have hk : k ≫ pullback.fst β u = pullback.fst β x := pullback.lift_fst _ _ h
  have hs : k ≫ pullback.snd β u = pullback.snd β x ≫ pullback.fst u v :=
    pullback.lift_snd _ _ h
  have h₁ : IsPullback k (pullback.snd β x) (pullback.snd β u) (pullback.fst u v) := by
    apply IsPullback.of_right _ hs (IsPullback.of_hasPullback β u)
    rw [hk]
    exact IsPullback.of_hasPullback β x
  have h₂ := h₁.paste_vert (IsPullback.of_hasPullback u v)
  rw [← pullback.condition] at h₂
  have hc : (pullback.snd β x ≫ pullback.snd u v) ≫ v = (k ≫ pullback.fst β u) ≫ β :=
    h₂.flip.w.trans (Category.assoc _ _ _).symm
  let q := hz.lift _ _ hc
  refine ⟨k,q,?_,hk,hs,?_⟩
  · apply IsPullback.flip
    apply IsPullback.of_right _ (hz.lift_snd _ _ hc) hz
    rw [show q ≫ z = _ from hz.lift_fst _ _ hc]
    exact h₂.flip
  · intro d hd he
    apply pullback.hom_ext
    · rw [Category.assoc,hk,hd]
    · rw [Category.assoc,hs,he]

#print axioms descendStageProduct
end Q484.HeightFull
