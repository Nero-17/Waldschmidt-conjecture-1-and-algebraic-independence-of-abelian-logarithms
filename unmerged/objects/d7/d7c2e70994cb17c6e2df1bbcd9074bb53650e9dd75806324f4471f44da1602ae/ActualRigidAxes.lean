import Q484.HeightFull.ActionArchAxes
import Q484.Mixed.Proper
import Mathlib.AlgebraicGeometry.Group.Abelian
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
private theorem rigidSection {D B Y S : Scheme} [IsIntegral D]
    (p : D ⟶ B) [UniversallyClosed p] [GeometricallyIntegral p]
    (s : B ⟶ D) (hs : s ≫ p = 𝟙 _)
    (f : D ⟶ Y) (i : Y ⟶ S) [IsSeparated i]
    (hi : f ≫ i = (p ≫ s ≫ f) ≫ i)
    (b : B) (a : Y) (h : ∀ x : D, p x = b → f x = a) :
    f = p ≫ s ≫ f := by
  obtain ⟨R,j,hj,ha,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top a)
  let x := genericPoint D
  have hr : Set.range (p.fiberι (p x) ≫ f) ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩
    rw [Scheme.Hom.comp_apply]
    by_contra hn
    have hc := p.isClosedMap _ ((j.isOpenMap.isOpen_range.preimage f.continuous).isClosed_compl)
    have hm : p x ∈ p '' (f ⁻¹' Set.range j)ᶜ := by
      refine ⟨p.fiberι (p x) z, hn, ?_⟩
      have ht := (p.range_fiberι (p x)).le ⟨z,rfl⟩
      exact ht
    have hb : p (s b) = b := by rw [← Scheme.Hom.comp_apply, hs]; rfl
    obtain ⟨w,hw,he⟩ := ((genericPoint_specializes (s b)).map p.continuous).mem_closed hc hm
    exact hw (show f w ∈ Set.range j by rw [h w (he.trans hb)]; exact ha)
  let e : Spec (B.residueField (p x)) ⟶ p.fiber (p x) :=
    Limits.pullback.lift (B.fromSpecResidueField (p x) ≫ s) (𝟙 _) (by simp [hs])
  haveI : UniversallyClosed (p.fiberToSpecResidueField (p x)) := by
    unfold Scheme.Hom.fiberToSpecResidueField; infer_instance
  have hc := Q484.Mixed.proper_to_affine (p.fiberToSpecResidueField (p x)) e
    (Limits.pullback.lift_snd ..) (IsOpenImmersion.lift j _ hr)
  have he : e ≫ p.fiberι (p x) = B.fromSpecResidueField (p x) ≫ s :=
    Limits.pullback.lift_fst ..
  have hh := congrArg (fun g => g ≫ j) hc
  simp only [Category.assoc, IsOpenImmersion.lift_fac, reassoc_of% he] at hh
  have hd : IsDominant (p.fiberι (p x)) := by
    refine ⟨Dense.mono ?_ (show Dense ({x} : Set D) from dense_iff_closure_eq.mpr (genericPoint_spec D))⟩
    rw [Set.singleton_subset_iff, p.range_fiberι]
    exact rfl
  apply ext_of_isDominant_of_isSeparated i hi (p.fiberι (p x))
  rw [p.fiber_fac_assoc]
  exact hh

theorem actualRigidAxes {K : Type} [Field K] {X : Over (Spec (.of K))}
    [GrpObj X] [IsCommMonObj X] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (op : X ⊗ X ⟶ X)
    (left : ∀ (T : Over (Spec (.of K))) (x : T ⟶ X), lift x (1 : T ⟶ X) ≫ op = 1)
    (right : ∀ (T : Over (Spec (.of K))) (x : T ⟶ X), lift (1 : T ⟶ X) x ≫ op = 1) :
    op = 1 := by
  let point : Spec (.of K) := IsLocalRing.closedPoint K
  let t : 𝟙_ (Over (Spec (.of K))) ⊗ X ⟶ X ⊗ X := η[X] ⊗ₘ 𝟙 X
  have ht : t ≫ op = 1 := by
    have h : t = lift 1 (snd _ _) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [t, MonObj.one_eq_one]
    rw [h, right]
  let s : X ⟶ X ⊗ X := lift (𝟙 X) 1
  haveI : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  haveI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  haveI : IsIntegral (X ⊗ X).left := by dsimp; infer_instance
  haveI : IsProper (fst X X).left := by dsimp; infer_instance
  haveI : GeometricallyIntegral (fst X X).left := by dsimp; infer_instance
  have hs : s.left ≫ (fst X X).left = 𝟙 _ := by simp [s]
  have he : (fst X X).left ≫ s.left ≫ op.left = (1 : X ⊗ X ⟶ X).left := by
    rw [← Over.comp_left, ← Over.comp_left]
    simp only [s,left,MonObj.comp_one]
  ext1
  rw [← he]
  apply rigidSection (fst X X).left s.left hs op.left X.hom (by rw [he]; simp)
    (η[X].left point) (η[X].left point)
  intro z hz
  have hz' : z ∈ Set.range t.left := by
    unfold t
    rw [Over.tensorHom_left]
    apply (Scheme.Pullback.range_map (𝟙 (Spec (.of K))) X.hom X.hom X.hom
      η[X].left (𝟙 X.left) (𝟙 _) (by simp) (by simp)).ge
    exact ⟨⟨point,hz.symm⟩,⟨(snd X X).left z,rfl⟩⟩
  obtain ⟨w,rfl⟩ := hz'
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ht, MonObj.one_eq_one,
    Over.comp_left, Scheme.Hom.comp_apply]
  exact congrArg _ (Subsingleton.elim _ _)
#print axioms actualRigidAxes
end Q484.HeightFull
