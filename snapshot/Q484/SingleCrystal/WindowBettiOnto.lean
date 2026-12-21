import Q484.SingleCrystal.WindowBettiPoint
import Q484.Division.Descent
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Geometry Q484.Readout Q484.Division WeierstrassCurve.Affine
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {K M L : Type} [Field K] [Field M] [Field L] [Algebra K M] [Algebra K L]
  [Algebra M L] [IsScalarTower K M L] [IsGalois M L]
  [DecidableEq M] [DecidableEq L] (W : WeierstrassCurve.Affine K)
  (B : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B]
  (b : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
  (hb : letI := weierstrassAction W L
        ∀ (g : L ≃ₐ[K] L) y, b (g • y) = g • b y)
local notation "P" => schemePoints B (Over.mk (fieldSpecMap K M))
include hb in
theorem windowBettiOnto (φ : P →+ Point (W.baseChange M))
    (cast : ∀ y, Point.map (W' := W) (IsScalarTower.toAlgHom K M L) (φ y) =
        b (towerPoints K M L B y)) : Function.Surjective φ := by
  let j := Point.map (W' := W) (IsScalarTower.toAlgHom K M L)
  intro z
  let a := b.symm (j z)
  let T := (IsScalarTower.toAlgHom K M L).fieldRange
  have fixed (g : L ≃ₐ[K] L) (hg : g ∈ T.fixingSubgroup) : g • a = a := by
    have hfix (x : M) : g (algebraMap M L x) = algebraMap M L x :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _ ⟨x,rfl⟩
    apply b.injective
    rw [hb,show b a = j z from b.apply_symm_apply _]
    change Point.map (W' := W) g.toAlgHom (j z) = j z
    cases z with
    | zero => rfl
    | some x y h =>
      unfold j
      simp only [Point.map_some]
      congr 1 <;> exact hfix _
  have desc := descendFixed B T.fixingSubgroup a fixed
  have ht : IntermediateField.fixedField T.fixingSubgroup = T := by
    apply le_antisymm
    · intro x hx
      change x ∈ Set.range (algebraMap M L)
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr
      intro g
      rw [IntermediateField.mem_fixedField_iff] at hx
      apply hx (g.restrictScalars K)
      rw [IntermediateField.mem_fixingSubgroup_iff]
      rintro _ ⟨m,rfl⟩
      exact g.commutes m
    · intro x hx
      rw [IntermediateField.mem_fixedField_iff]
      exact fun g hg => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg x hx
  rw [ht] at desc
  obtain ⟨v,hv⟩ := desc
  let f : M →+* T := (algebraMap M L).codRestrict T.toSubring (fun x => ⟨x,rfl⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro x y eq
      exact (algebraMap M L).injective (congrArg Subtype.val eq)
    · intro x
      obtain ⟨m,hm⟩ := x.property
      exact ⟨m,Subtype.ext hm⟩
  let e := (RingEquiv.ofBijective f hf).symm
  let y := Spec.map (CommRingCat.ofHom e.toRingHom) ≫ v.toMul.left
  have hy : fieldSpecMap M L ≫ y = a.toMul.left := by
    have eq : fieldSpecMap M L ≫ Spec.map (CommRingCat.ofHom e.toRingHom) =
        fieldSpecMap T L := by
      unfold fieldSpecMap
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      ext x
      exact congrArg Subtype.val ((RingEquiv.ofBijective f hf).apply_symm_apply x)
    unfold y
    rw [← Category.assoc,eq]
    exact congrArg (fun p : schemePoints B (Over.mk (fieldSpecMap K L)) => p.toMul.left) hv
  have hw : y ≫ B.hom = fieldSpecMap K M := by
    have : Epi (fieldSpecMap M L) := fieldSpecMap_epi _ _
    apply (cancel_epi (fieldSpecMap M L)).mp
    rw [← Category.assoc,hy]
    exact (Over.w a.toMul).trans (Over.w (towerArrow K M L)).symm
  let u : P := Additive.ofMul (Over.homMk y hw)
  have hu : towerPoints K M L B u = a := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    exact hy
  refine ⟨u,Point.map_injective (IsScalarTower.toAlgHom K M L) ?_⟩
  rw [cast,hu]
  exact b.apply_symm_apply _
#print axioms windowBettiOnto
end
end Q484.JointCrystal
