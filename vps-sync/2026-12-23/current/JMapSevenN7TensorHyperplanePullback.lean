import N7TensorBaseChangeOpen

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.PackSeven
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
open scoped QuotientRing

private theorem n7Kill {B S : Type} [CommRing B] [CommRing S]
    (u : B →+* S) (d : B) (hd : u d = 0) :
    ∀ x ∈ Ideal.span ({d} : Set B), u x = 0 := by
  intro x hx
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
  rw [map_mul,hd,zero_mul]

private theorem n7PrincipalSquare {B S : Type} [CommRing B] [CommRing S]
    (u : B →+* S) (d : B) :
    let D := Ideal.span ({d} : Set B)
    let E := Ideal.span ({u d} : Set S)
    ∃ v : CommRingCat.of (B ⧸ D) ⟶ CommRingCat.of (S ⧸ E),
      IsPushout (CommRingCat.ofHom u) (CommRingCat.ofHom (Ideal.Quotient.mk D))
        (CommRingCat.ofHom (Ideal.Quotient.mk E)) v := by
  intro D E
  let a := CommRingCat.ofHom u
  let b := CommRingCat.ofHom (Ideal.Quotient.mk D)
  let c := CommRingCat.ofHom (Ideal.Quotient.mk E)
  have hd : Ideal.Quotient.mk D d = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self d)
  have he : ((Ideal.Quotient.mk E).comp u) d = 0 := by
    change Ideal.Quotient.mk E (u d) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (u d))
  let v := CommRingCat.ofHom (Ideal.Quotient.lift D ((Ideal.Quotient.mk E).comp u) (n7Kill ((Ideal.Quotient.mk E).comp u) d he))
  have sq : a ≫ c = b ≫ v := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    rfl
  have eq (t : PushoutCocone a b) (x : B) :
      t.inl.hom (u x) = t.inr.hom (Ideal.Quotient.mk D x) :=
    congrArg (fun m : CommRingCat.of B ⟶ t.pt => m.hom x) t.condition
  have kill (t : PushoutCocone a b) : t.inl.hom (u d) = 0 := by
    rw [eq t,hd,map_zero]
  let desc := fun t : PushoutCocone a b =>
    CommRingCat.ofHom (Ideal.Quotient.lift E t.inl.hom (n7Kill t.inl.hom (u d) (kill t)))
  refine ⟨v,⟨⟨sq⟩,⟨PushoutCocone.IsColimit.mk sq desc ?_ ?_ ?_⟩⟩⟩
  · intro t
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    rfl
  · intro t
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective (I := D) y
    exact eq t x
  · intro t m hm _
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective (I := E) y
    exact congrArg (fun r : CommRingCat.of S ⟶ t.pt => r.hom x) hm

theorem n7TensorHyperplanePullback {K : Type} [Field K] (M : Type) [Field M] [Algebra K M]
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hproj : f ≫ projection I K = A.variety.hom) (j i : I) :
    let V := f ⁻¹ᵁ U K j
    let hV : IsAffineOpen V := (affine_U K j).preimage f
    let B := Γ(A.variety.left,V)
    let S := M ⊗[K] B
    let d := fun i : I => f.app (U K j) (sectionEquiv K j (ratio K j i))
    let p := pullback.fst (fieldSpecMap K M) A.variety.hom
    let q := pullback.snd (fieldSpecMap K M) A.variety.hom
    let W := q ⁻¹ᵁ V
    let inc : B →ₐ[K] S := Algebra.TensorProduct.includeRight
    let D := Ideal.span ({d i} : Set B)
    let E := Ideal.span ({(1 : M) ⊗ₜ[K] d i} : Set S)
    let z := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk D)) ≫ hV.isoSpec.inv
    let r := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk E))
    IsClosedImmersion z ∧
    ∃ e : Spec (.of S) ≅ W.toScheme,
      e.hom ≫ W.ι ≫ p = Spec.map (CommRingCat.ofHom (algebraMap M S)) ∧
      e.hom ≫ W.ι ≫ q = Spec.map (CommRingCat.ofHom inc.toRingHom) ≫ hV.fromSpec ∧
      IsClosedImmersion (r ≫ e.hom) ∧
      ∃ v : CommRingCat.of (B ⧸ D) ⟶ CommRingCat.of (S ⧸ E),
        (r ≫ e.hom) ≫ (q ∣_ V) = Spec.map v ≫ z ∧
        IsPullback (r ≫ e.hom) (Spec.map v) (q ∣_ V) z := by
  intro V hV B S d p q W inc D E z r
  obtain ⟨e,hp,hq,_⟩ := n7TensorBaseChangeOpen M A f hproj j
  have leg : Spec.map (CommRingCat.ofHom inc.toRingHom) ≫ hV.isoSpec.inv =
      e.hom ≫ (q ∣_ V) := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc,Category.assoc,morphismRestrict_ι]
    exact hq.symm
  obtain ⟨v,hv⟩ := n7PrincipalSquare inc.toRingHom (d i)
  have chart := isPullback_SpecMap_of_isPushout _ _ _ _ hv
  have sq : IsPullback (r ≫ e.hom) (Spec.map v) (q ∣_ V) z := by
    refine chart.of_iso (Iso.refl _) e (Iso.refl _) hV.isoSpec.symm ?_ ?_ leg ?_
    · rw [Iso.refl_hom,Category.id_comp] <;> rfl
    · simp
    · rw [Iso.refl_hom,Category.id_comp] <;> rfl
  haveI hc : IsClosedImmersion r :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Ideal.Quotient.mk E)) Ideal.Quotient.mk_surjective
  haveI hb : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk D))) :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Ideal.Quotient.mk D)) Ideal.Quotient.mk_surjective
  exact ⟨by unfold z; infer_instance,e,hp,hq,inferInstance,v,sq.w,sq⟩

#print axioms n7TensorHyperplanePullback
end Q484.PackSeven
