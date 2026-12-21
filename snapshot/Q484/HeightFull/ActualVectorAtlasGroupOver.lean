import Q484.HeightFull.ActualVectorAtlasGroupPull
import Q484.HeightFull.ActualVectorAtlasGroup

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
variable {R S : Scheme.{0}} (B : Over R) [GrpObj B] (π : S ⟶ B.left)

theorem overOps (e : R ⟶ S) (n : S ⟶ S)
    (m : Limits.pullback (π ≫ B.hom) (π ≫ B.hom) ⟶ S)
    (he : e ≫ π = (1 : Over.mk (𝟙 R) ⟶ B).left)
    (hn : n ≫ π = π ≫ ((𝟙 B)⁻¹).left)
    (hm : m ≫ π = productBase π B.hom (fst B B * snd B B).left) :
    let X := Over.mk (π ≫ B.hom)
    ∃ (p : X ⟶ B) (u : 𝟙_ (Over R) ⟶ X) (v : X ⟶ X) (w : X ⊗ X ⟶ X),
      p.left = π ∧ u.left = e ∧ v.left = n ∧ w.left = m ∧
      w ≫ p = (fst X X ≫ p) * (snd X X ≫ p) := by
  intro X
  let p : X ⟶ B := Over.homMk π rfl
  let u : 𝟙_ (Over R) ⟶ X := Over.homMk e (by
    change e ≫ π ≫ B.hom = 𝟙 R
    rw [← Category.assoc,he,Over.w]; rfl)
  let v : X ⟶ X := Over.homMk n (by
    change n ≫ π ≫ B.hom = π ≫ B.hom
    rw [← Category.assoc,hn,Category.assoc,Over.w])
  let k := lift (fst X X ≫ p) (snd X X ≫ p)
  have hk : k.left = pairBase π B.hom := by
    apply Limits.pullback.hom_ext
    · unfold pairBase
      rw [Limits.pullback.lift_fst]
      exact congrArg (fun f => f.left) (lift_fst (fst X X ≫ p) (snd X X ≫ p))
    · unfold pairBase
      rw [Limits.pullback.lift_snd]
      exact congrArg (fun f => f.left) (lift_snd (fst X X ≫ p) (snd X X ≫ p))
  have hb : m ≫ π = (k ≫ (fst B B * snd B B)).left := by
    change m ≫ π = k.left ≫ (fst B B * snd B B).left
    rw [hk]
    exact hm
  let w : X ⊗ X ⟶ X := Over.homMk m (by
    change m ≫ π ≫ B.hom = (X ⊗ X).hom
    rw [← Category.assoc,hb,Over.w])
  refine ⟨p,u,v,w,rfl,rfl,rfl,rfl,?_⟩
  have hw : w ≫ p = k ≫ (fst B B * snd B B) := by
    apply Over.OverMorphism.ext
    exact hb
  rw [hw,MonObj.comp_mul]
  unfold k
  rw [lift_fst,lift_snd]

#print axioms overOps
end
end Q484.HeightFull.ActualVectorAtlas
