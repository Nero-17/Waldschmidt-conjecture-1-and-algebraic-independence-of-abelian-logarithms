import Q484.HeightFull.DescendChange
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] {G B T : Over (Spec (.of K))} [GrpObj G] [GrpObj B]
  {π : G ⟶ B} [IsMonHom π] {c : T ⟶ G}

theorem descendChartChange (ker : IsPullback c (lineBase _) π 1)
    (U : Over (Spec (.of K))) :
    let p := pullback.fst (lineBase U) (lineBase T)
    let q := pullback.snd (lineBase U) (lineBase T)
    ∃ a : ∀ s t : U ⟶ G, s ≫ π = t ≫ π → (pullback (lineBase U) (lineBase T) ⟶
        pullback (lineBase U) (lineBase T)),
      (∀ s t h, a s t h ≫ p = p) ∧
      (∀ s t h, a s t h ≫ ((p ≫ s) * (q ≫ c)) = (p ≫ t) * (q ≫ c)) ∧
      (∀ s, a s s rfl = 𝟙 _) ∧
      ∀ s t u h k, a t u k ≫ a s t h = a s u (h.trans k) := by
  intro p q
  obtain ⟨tr,ht,_,_,_⟩ := descendChange ker
  let a := fun (s t : U ⟶ G) (h : s ≫ π = t ≫ π) =>
    pullback.lift (f := lineBase U) (g := lineBase T) p (tr _ (p ≫ s) (p ≫ t) (by rw [Category.assoc,Category.assoc,h]) q)
      (lineBase_unique _ _)
  have hp (s t : U ⟶ G) (h : s ≫ π = t ≫ π) : a s t h ≫ p = p :=
    pullback.lift_fst _ _ _
  have hx (s t : U ⟶ G) (h : s ≫ π = t ≫ π) :
      a s t h ≫ ((p ≫ s) * (q ≫ c)) = (p ≫ t) * (q ≫ c) := by
    rw [MonObj.comp_mul,← Category.assoc,hp s t h,← Category.assoc]
    unfold a q
    rw [pullback.lift_snd,ht]
    group
  have ext (s : U ⟶ G) (f g : pullback (lineBase U) (lineBase T) ⟶
      pullback (lineBase U) (lineBase T)) (e : f ≫ p = g ≫ p)
      (w : f ≫ ((p ≫ s) * (q ≫ c)) = g ≫ ((p ≫ s) * (q ≫ c))) : f = g := by
    apply pullback.hom_ext e
    apply ker.hom_ext _ (lineBase_unique _ _)
    rw [MonObj.comp_mul,MonObj.comp_mul,← Category.assoc,← Category.assoc g p,e] at w
    rw [Category.assoc,Category.assoc]
    exact mul_left_cancel w
  refine ⟨a,hp,hx,?_,?_⟩
  · intro s
    apply ext s <;> simp only [hp,hx,Category.id_comp]
  · intro s t u h k
    apply ext s <;> simp only [Category.assoc,hp,hx]

#print axioms descendChartChange
end Q484.HeightFull
