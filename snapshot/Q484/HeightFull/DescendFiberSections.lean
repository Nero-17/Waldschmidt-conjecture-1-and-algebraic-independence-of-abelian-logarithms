import Q484.HeightFull.DescendFiberChange
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem descendFiberSections {K : Type} [Field K]
    {G B : Over (Spec (.of K))} (π : G ⟶ B)
    {R : Scheme.{0}} (b : Spec (.of K) ⟶ R) (Z : Over R)
    (e : B ≅ (Over.pullback b).obj Z)
    {J : Type} (U : J → B.left.Opens) (V : J → Z.left.Opens)
    (hV : ∀ i, (pullback.fst Z.hom b) ⁻¹ᵁ V i = e.inv.left ⁻¹ᵁ U i)
    (sec : ∀ i, (U i).toScheme ⟶ G.left) (hsec : ∀ i, sec i ≫ π.left = (U i).ι)
    (A : Z.left.Opens) :
    let F := Over.mk (pullback.fst b (A.ι ≫ Z.hom))
    ∃ a : F ⟶ B, (a ≫ e.hom).left ≫ pullback.fst Z.hom b =
      pullback.snd b (A.ι ≫ Z.hom) ≫ A.ι ∧
      ∀ i, A ≤ V i → ∃ (s : F ⟶ G) (l : F.left ⟶ (U i).toScheme),
        s ≫ π = a ∧ l ≫ (U i).ι = a.left ∧ s.left = l ≫ sec i := by
  intro F
  let r := pullback.snd b (A.ι ≫ Z.hom) ≫ A.ι
  have hr : r ≫ Z.hom = pullback.fst b (A.ι ≫ Z.hom) ≫ b := by
    unfold r
    rw [Category.assoc,pullback.condition]
  let m : F ⟶ (Over.pullback b).obj Z :=
    Over.homMk (pullback.lift _ _ hr) (pullback.lift_snd _ _ hr)
  have hm : m.left ≫ pullback.fst Z.hom b = r := pullback.lift_fst _ _ hr
  let a := m ≫ e.inv
  refine ⟨a,?_,?_⟩
  · unfold a
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    exact hm
  intro i hi
  have ha : Set.range a.left ⊆ Set.range (U i).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    change m.left x ∈ (e.inv.left ⁻¹ᵁ U i)
    rw [← hV]
    change (m.left ≫ pullback.fst Z.hom b) x ∈ V i
    rw [hm]
    exact hi ((pullback.snd b (A.ι ≫ Z.hom)) x).property
  let l := IsOpenImmersion.lift (U i).ι a.left ha
  have hl : (l ≫ sec i) ≫ π.left = a.left := by
    rw [Category.assoc,hsec]
    exact IsOpenImmersion.lift_fac _ _ _
  have hw : (l ≫ sec i) ≫ G.hom = F.hom := by
    rw [← Over.w π,← Category.assoc,hl,Over.w]
  exact ⟨Over.homMk _ hw,l,Over.OverMorphism.ext hl,IsOpenImmersion.lift_fac _ _ ha,rfl⟩

#print axioms descendFiberSections
end Q484.HeightFull
