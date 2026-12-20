import Q484.HeightFull.ActionRankLocalizeLimit
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {K : Type} [Field K] {G B T : Over (Spec (.of K))} [GrpObj G] [GrpObj B]
  {π : G ⟶ B} [IsMonHom π] {c : T ⟶ G}

theorem descendChange (ker : IsPullback c (lineBase _) π 1) :
    ∃ tr : ∀ (U : Over (Spec (.of K))) (s t : U ⟶ G), s ≫ π = t ≫ π → (U ⟶ T) → (U ⟶ T),
      (∀ U s t h z, tr U s t h z ≫ c = (s⁻¹ * t) * (z ≫ c)) ∧
      (∀ U s z, tr U s s rfl z = z) ∧
      (∀ U s t u h k z, tr U s t h (tr U t u k z) = tr U s u (h.trans k) z) ∧
      ∀ U V (f : V ⟶ U) s t h z, f ≫ tr U s t h z =
        tr V (f ≫ s) (f ≫ t) (by rw [Category.assoc,Category.assoc,h]) (f ≫ z) := by
  have hc : c ≫ π = 1 := ker.w.trans (MonObj.comp_one _)
  have ext {U : Over (Spec (.of K))} {x y : U ⟶ T} (e : x ≫ c = y ≫ c) : x = y :=
    ker.hom_ext e (lineBase_unique _ _)
  have factor (U : Over (Spec (.of K))) (s t : U ⟶ G) (h : s ≫ π = t ≫ π) (z : U ⟶ T) :
      ∃ y : U ⟶ T, y ≫ c = (s⁻¹ * t) * (z ≫ c) := by
    have w : ((s⁻¹ * t) * (z ≫ c)) ≫ π = lineBase U ≫
        (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B) := by
      rw [MonObj.mul_comp,MonObj.mul_comp,GrpObj.inv_comp,h,Category.assoc,hc,
        MonObj.comp_one,MonObj.comp_one,inv_mul_cancel,one_mul]
    exact ⟨ker.lift _ _ w,ker.lift_fst _ _ w⟩
  choose tr ht using factor
  refine ⟨tr,ht,?_,?_,?_⟩
  · intro U s z
    apply ext
    rw [ht,inv_mul_cancel,one_mul]
  · intro U s t u h k z
    apply ext
    rw [ht,ht,ht]
    group
  · intro U V f s t h z
    apply ext
    rw [Category.assoc,ht,ht,MonObj.comp_mul,MonObj.comp_mul,GrpObj.comp_inv,Category.assoc]

#print axioms descendChange
end Q484.HeightFull
