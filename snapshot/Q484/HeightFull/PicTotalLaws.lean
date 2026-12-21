import Q484.HeightFull.PicTotalLaw
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry CategoryTheory.Limits
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] (C : AbelianVariety K) {G : Over (Spec (.of K))}
    {I : Type*} {U : I → C.variety.left.Opens} {π : G ⟶ C.variety}
    (E : ∀ {T : Scheme.{0}} (f : PicFrame (B := C.variety) U T), Γ(T, ⊤)ˣ ≃ PicGeoPt π.left f.base)
    (cover : ∀ t : C.variety.left, ∃ i, t ∈ U i)
    (ratio : ∀ (X : Over (Spec (.of K))) (x y : X ⟶ G), x ≫ π = y ≫ π →
      ∃ u : Γ(X.left, ⊤)ˣ, PicGeoRatioSpec E x.left y.left u)
    (a : Over.mk (𝟙 (Spec (.of K))) ⟶ G) (ha : a ≫ π = 1)




include cover ratio ha in
theorem picTotalLaws
    (p : ∀ X : Over (Spec (.of K)), (X ⟶ G) → (X ⟶ G) → (X ⟶ G))
    (nat : ∀ {X Y : Over (Spec (.of K))} (g : Y ⟶ X) (x y : X ⟶ G),
      g ≫ p X x y = p Y (g ≫ x) (g ≫ y))
    (base : ∀ X (x y : X ⟶ G), p X x y ≫ π = (x ≫ π) * (y ≫ π))
    (scale : ∀ (X : Over (Spec (.of K))) (x x' y y' : X ⟶ G) (u v : Γ(X.left, ⊤)ˣ),
      PicGeoRatioSpec E x.left x'.left u → PicGeoRatioSpec E y.left y'.left v →
      PicGeoRatioSpec E (p X x y).left (p X x' y').left (u*v)) :
    (∀ X (x y : X ⟶ G), p X x y = p X y x) ∧
    (∀ X (x y z : X ⟶ G), p X (p X x y) z = p X x (p X y z)) := by
  have comm (X : Over (Spec (.of K))) (x y : X ⟶ G) : p X x y = p X y x := by
    refine picTotalLaw C E cover ratio a ha (D := Fin 2)
      (fun Y z => p Y (z 0) (z 1)) (fun Y z => p Y (z 1) (z 0))
      (fun _ _ g z => nat g _ _) (fun _ _ g z => nat g _ _) ?_ ?_ rfl X ![x,y]
    · intro Y z
      rw [base,base,mul_comm]
    · intro Y z t u h
      refine ⟨u 0 * u 1,scale Y (z 0) (t 0) (z 1) (t 1) _ _ (h 0) (h 1),?_⟩
      rw [mul_comm]
      exact scale Y (z 1) (t 1) (z 0) (t 0) _ _ (h 1) (h 0)
  refine ⟨comm,?_⟩
  intro X x y z
  refine picTotalLaw C E cover ratio a ha (D := Fin 3)
    (fun Y t => p Y (p Y (t 0) (t 1)) (t 2))
    (fun Y t => p Y (t 0) (p Y (t 1) (t 2))) ?_ ?_ ?_ ?_
    (comm _ (p _ a a) a) X ![x,y,z]
  · intro Y Z g t
    rw [nat,nat]
  · intro Y Z g t
    rw [nat,nat]
  · intro Y t
    rw [base,base,base,base,mul_assoc]
  · intro Y s t u h
    refine ⟨u 0 * u 1 * u 2,?_,?_⟩
    · exact scale Y (p Y (s 0) (s 1)) (p Y (t 0) (t 1)) (s 2) (t 2) _ _
        (scale Y (s 0) (t 0) (s 1) (t 1) _ _ (h 0) (h 1)) (h 2)
    · rw [mul_assoc]
      exact scale Y (s 0) (t 0) (p Y (s 1) (s 2)) (p Y (t 1) (t 2)) _ _ (h 0)
        (scale Y (s 1) (t 1) (s 2) (t 2) _ _ (h 1) (h 2))

#print axioms picTotalLaws
end Q484.HeightFull
