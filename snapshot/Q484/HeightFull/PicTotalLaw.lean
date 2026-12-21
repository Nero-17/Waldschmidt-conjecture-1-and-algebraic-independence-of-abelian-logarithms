import Q484.HeightFull.PicTotalDefect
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
theorem picTotalLaw {D : Type} [Fintype D]
    (l r : ∀ X : Over (Spec (.of K)), (D → (X ⟶ G)) → (X ⟶ G))
    (left : ∀ (X Y : Over (Spec (.of K))) (g : Y ⟶ X) (x : D → (X ⟶ G)),
      g ≫ l X x = l Y (fun i => g ≫ x i))
    (right : ∀ (X Y : Over (Spec (.of K))) (g : Y ⟶ X) (x : D → (X ⟶ G)),
      g ≫ r X x = r Y (fun i => g ≫ x i))
    (base : ∀ X x, l X x ≫ π = r X x ≫ π)
    (scale : ∀ (X : Over (Spec (.of K))) (x y : D → (X ⟶ G)) (u : D → Γ(X.left, ⊤)ˣ),
      (∀ i, PicGeoRatioSpec E (x i).left (y i).left (u i)) →
      ∃ v : Γ(X.left, ⊤)ˣ, PicGeoRatioSpec E (l X x).left (l X y).left v ∧
        PicGeoRatioSpec E (r X x).left (r X y).left v)
    (norm : l _ (fun _ => a) = r _ (fun _ => a)) (X : Over (Spec (.of K))) (x : D → (X ⟶ G)) :
    l X x = r X x := by
  choose F h using fun Y y => ratio Y (l Y y) (r Y y) (base Y y)
  have nat (Y Z : Over (Spec (.of K))) (g : Z ⟶ Y) (y : D → (Y ⟶ G)) :
      F Z (fun i => g ≫ y i) = picGeoGlueUnit g.left (F Y y) := by
    have t := h Z (fun i => g ≫ y i)
    rw [← left,← right] at t
    exact picGeoConstantRatioNat E cover g.left (h Y y) t
  have independent (Y : Over (Spec (.of K))) (y z : D → (Y ⟶ G))
      (eq : ∀ i, y i ≫ π = z i ≫ π) : F Y y = F Y z := by
    choose u hu using fun i => ratio Y (y i) (z i) (eq i)
    obtain ⟨v,hv,hw⟩ := scale Y y z u hu
    exact picDefectSquare E cover (h Y y) (h Y z) hv hw
  have hi := h _ (fun _ => a)
  rw [norm] at hi
  have hz := picGeoRatioSpecUnique E cover hi (picDefectSelf E _)
  have eq := picGeoConstantLiftPower C E cover F nat independent (fun _ => a) (fun _ => ha) hz X x
  have hu := h X x
  rw [eq] at hu
  exact Over.OverMorphism.ext (picDefectEq E cover hu)

#print axioms picTotalLaw
end Q484.HeightFull
