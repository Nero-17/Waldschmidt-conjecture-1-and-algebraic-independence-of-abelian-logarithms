import Q484.Projection.Cech
import Q484.HeightFull.VectorOpenTower

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem actualAffineCoordinatePushout {R A B P : CommRingCat.{0}}
    {f : R ⟶ A} {g : R ⟶ B} {i : A ⟶ P} {j : B ⟶ P}
    (sq : IsPushout f g i j) (z : P) :
    z ∈ Subring.closure (Set.range i.hom ∪ Set.range j.hom) := by
  let S := Subring.closure (Set.range i.hom ∪ Set.range j.hom)
  let u : A ⟶ CommRingCat.of S := CommRingCat.ofHom
    (i.hom.codRestrict S (fun a => Subring.subset_closure (Or.inl ⟨a,rfl⟩)))
  let v : B ⟶ CommRingCat.of S := CommRingCat.ofHom
    (j.hom.codRestrict S (fun b => Subring.subset_closure (Or.inr ⟨b,rfl⟩)))
  let t : CommRingCat.of S ⟶ P := CommRingCat.ofHom S.subtype
  have h : f ≫ u = g ≫ v := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change (u (f x) : S) = (v (g x) : S)
    apply Subtype.ext
    exact ConcreteCategory.congr_hom sq.w x
  have e : sq.desc u v h ≫ t = 𝟙 P := by
    apply sq.hom_ext
    · rw [← Category.assoc, sq.inl_desc, Category.comp_id]
      rfl
    · rw [← Category.assoc, sq.inr_desc, Category.comp_id]
      rfl
  change z ∈ S
  have hz : (sq.desc u v h z : S).val = z := ConcreteCategory.congr_hom e z
  exact hz ▸ (sq.desc u v h z : S).property

theorem actualAffineCoordinatePullback {K : Type} [Field K] [Algebra K ℂ]
    {X : Scheme.{0}} [IsAffine X] (f : X ⟶ Spec (.of K))
    (z : Γ(pullback f (fieldSpecMap K ℂ),⊤)) :
    z ∈ Subring.closure (Set.range (pullback.fst f (fieldSpecMap K ℂ)).appTop.hom ∪
      Set.range (pullback.snd f (fieldSpecMap K ℂ)).appTop.hom) := by
  exact actualAffineCoordinatePushout
    (isPushout_appTop_of_isPullback (IsPullback.of_hasPullback f (fieldSpecMap K ℂ))) z

#print axioms actualAffineCoordinatePullback
end Q484.HeightFull

