import Q484.HeightFull.DescendChange
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem descendFiberChange {K : Type} [Field K]
    {G B T : Over (Spec (.of K))} [GrpObj G] [GrpObj B]
    {π : G ⟶ B} [IsMonHom π] {c : T ⟶ G}
    (ker : IsPullback c (lineBase _) π 1)
    {R W D : Scheme.{0}} (b : Spec (.of K) ⟶ R) (u : W ⟶ R) (v : D ⟶ R)
    (z : T.left ⟶ D) (hz : IsPullback z T.hom v b) :
    let x := pullback.fst u v ≫ u
    let P := Over.mk (pullback.fst b x)
    let F := Over.mk (pullback.fst b u)
    ∃ (w : P ⟶ F) (q : P ⟶ T),
      w.left ≫ pullback.snd b u = pullback.snd b x ≫ pullback.fst u v ∧
      q.left ≫ z = pullback.snd b x ≫ pullback.snd u v ∧
      ∀ s t : F ⟶ G, s ≫ π = t ≫ π →
        ∃ d : P ⟶ P, d ≫ w = w ∧
          d ≫ ((w ≫ s) * (q ≫ c)) = (w ≫ t) * (q ≫ c) := by
  intro x P F
  let r := pullback.snd b x ≫ pullback.fst u v
  let l := pullback.snd b x ≫ pullback.snd u v
  have hr : pullback.fst b x ≫ b = r ≫ u := by
    rw [pullback.condition]
    exact (Category.assoc _ _ _).symm
  have hl : l ≫ v = pullback.fst b x ≫ b := by
    unfold l
    rw [Category.assoc,← pullback.condition,hr]
    exact (Category.assoc _ _ _).symm
  let w : P ⟶ F := Over.homMk (pullback.lift _ _ hr) (pullback.lift_fst _ _ hr)
  let q : P ⟶ T := Over.homMk (hz.lift _ _ hl) (hz.lift_snd _ _ hl)
  have hw : w.left ≫ pullback.snd b u = r := pullback.lift_snd _ _ hr
  refine ⟨w,q,hw,hz.lift_fst _ _ hl,?_⟩
  intro s t h
  obtain ⟨tr,ht,_,_,_⟩ := descendChange ker
  have he : (w ≫ s) ≫ π = (w ≫ t) ≫ π := by rw [Category.assoc,Category.assoc,h]
  let y := tr P (w ≫ s) (w ≫ t) he q
  have hy : r ≫ u = (y.left ≫ z) ≫ v := by
    rw [Category.assoc y.left z,hz.w,← Category.assoc y.left,Over.w,← hr]
    <;> rfl
  let m := pullback.lift r (y.left ≫ z) hy
  have hm : pullback.fst b x ≫ b = m ≫ x := by
    unfold x m
    rw [← Category.assoc,pullback.lift_fst]
    exact hr
  let d : P ⟶ P := Over.homMk (pullback.lift _ _ hm) (pullback.lift_fst _ _ hm)
  have hd : d.left ≫ pullback.snd b x = m := pullback.lift_snd _ _ hm
  have dw : d ≫ w = w := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (Over.w (d ≫ w)).trans (Over.w w).symm
    · change (d.left ≫ w.left) ≫ pullback.snd b u = _
      rw [Category.assoc,hw]
      unfold r
      rw [← Category.assoc,hd]
      exact pullback.lift_fst _ _ hy
  have dq : d ≫ q = y := by
    apply Over.OverMorphism.ext
    apply hz.hom_ext _ ((Over.w (d ≫ q)).trans (Over.w y).symm)
    change (d.left ≫ q.left) ≫ z = _
    rw [Category.assoc,show q.left ≫ z = l from hz.lift_fst _ _ hl]
    unfold l
    rw [← Category.assoc,hd]
    exact pullback.lift_snd _ _ hy
  refine ⟨d,dw,?_⟩
  rw [MonObj.comp_mul,← Category.assoc,dw,← Category.assoc d q,dq]
  unfold y
  rw [ht]
  group

#print axioms descendFiberChange
end Q484.HeightFull
