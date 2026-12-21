import Q484.HeightFull.PicTotalProduct
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {K : Type} [Field K] {B G : Over (Spec (.of K))} [GrpObj B]
    {I : Type*} {U : I → B.left.Opens} {π : G ⟶ B}

theorem picGeoLiftOrigin
    (E : ∀ {T : Scheme.{0}} (f : PicFrame (B := B) U T), Γ(T, ⊤)ˣ ≃ PicGeoPt π.left f.base)
    (cover : ∀ t : B.left, ∃ i, t ∈ U i) :
    ∃ a : Over.mk (𝟙 (Spec (.of K))) ⟶ G, a ≫ π = 1 := by
  let X := Over.mk (𝟙 (Spec (.of K)))
  let p : X ⟶ B := 1
  obtain ⟨i,hi⟩ := cover (p.left (⊥ : PrimeSpectrum K))
  have hr : Set.range p.left ⊆ Set.range (U i).ι := by
    rintro _ ⟨z,rfl⟩
    rw [show z = (⊥ : PrimeSpectrum K) from @Subsingleton.elim (PrimeSpectrum K) _ _ _]
    exact ⟨⟨_,hi⟩,rfl⟩
  let f : PicFrame (B := B) U X.left := ⟨i,IsOpenImmersion.lift (U i).ι p.left hr⟩
  have hp : (E f 1).val ≫ π.left = p.left :=
    (E f 1).property.trans (IsOpenImmersion.lift_fac (U i).ι p.left hr)
  have he : (E f 1).val ≫ G.hom = X.hom := by
    rw [← Over.w π,← Category.assoc,hp,Over.w]
  let a : X ⟶ G := Over.homMk (E f 1).val he
  exact ⟨a,Over.OverMorphism.ext hp⟩

noncomputable def picGeoLiftUnit (a : Over.mk (𝟙 (Spec (.of K))) ⟶ G) :
    𝟙_ (Over (Spec (.of K))) ⟶ G :=
  let X := 𝟙_ (Over (Spec (.of K)))
  (Over.homMk X.hom (Category.comp_id _) : X ⟶ Over.mk (𝟙 (Spec (.of K)))) ≫ a

#print axioms picGeoLiftOrigin
#print axioms picGeoLiftUnit
end Q484.HeightFull
