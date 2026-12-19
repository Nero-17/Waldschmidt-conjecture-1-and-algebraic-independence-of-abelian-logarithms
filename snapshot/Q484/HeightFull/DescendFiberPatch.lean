import Q484.HeightFull.DescendFiberLocal
import Q484.HeightFull.DescendProductAtlas
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem descendFiberPatch {R K J I : Type} [CommRing R] [Field K] [Algebra R K]
    {G B W : Over (Spec (.of K))} [GrpObj G] [GrpObj B] {π : G ⟶ B} [IsMonHom π]
    {c : schemeTorus K J ⟶ G} (ker : IsPullback c (lineBase _) π 1)
    (U : I → B.left.Opens) (sec : ∀ i, (U i).toScheme ⟶ G.left)
    (hsec : ∀ i, sec i ≫ π.left = (U i).ι) (base : W ⟶ B)
    (Z : Over (Spec (.of R))) (e : B ≅ (Over.pullback (goodOpenSpec R K)).obj Z)
    (V : I → Z.left.Opens)
    (hV : ∀ i, (pullback.fst Z.hom (goodOpenSpec R K)) ⁻¹ᵁ V i = e.inv.left ⁻¹ᵁ U i)
    {P S : Scheme.{0}} (s : S ⟶ Z.left) (p : P ⟶ S) (q : P ⟶ (schemeTorus R J).left)
    (hp : IsPullback p q (s ≫ Z.hom) (schemeTorus R J).hom)
    (a : W.left ⟶ S) (ha : a ≫ s = (base ≫ e.hom).left ≫ pullback.fst Z.hom (goodOpenSpec R K))
    (i : I) (hi : Set.range base.left ⊆ Set.range (U i).ι) :
    let A := p ⁻¹ᵁ (s ⁻¹ᵁ V i)
    (∀ g : W ⟶ G, g ≫ π = base →
      ∃ y : W.left ⟶ A.toScheme, y ≫ A.ι ≫ p = a ∧
        descendFiberValue c U sec base i ((y ≫ A.ι) ≫ q) g) ∧
    (∀ y : W.left ⟶ A.toScheme, y ≫ A.ι ≫ p = a →
      ∃ g : W ⟶ G, g ≫ π = base ∧ descendFiberValue c U sec base i ((y ≫ A.ι) ≫ q) g) := by
  intro A
  obtain ⟨forward,back⟩ := descendFiberLocal (R := R) (base := base) ker hsec i
    (IsOpenImmersion.lift _ _ hi) (IsOpenImmersion.lift_fac _ _ hi)
  have hw : a ≫ s ≫ Z.hom = W.hom ≫ goodOpenSpec R K := by
    rw [← Category.assoc,ha,Category.assoc,pullback.condition,← Category.assoc]
    exact congrArg (fun t => t ≫ goodOpenSpec R K) (Over.w (base ≫ e.hom))
  constructor
  · intro g hg
    obtain ⟨x,hx,hg'⟩ := forward g hg
    let b := hp.lift a x (hw.trans hx.symm)
    have hb : b ≫ p = a := hp.lift_fst _ _ _
    have ht : b ≫ q = x := hp.lift_snd _ _ _
    have hr : Set.range b ⊆ Set.range A.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t,rfl⟩
      change ((b ≫ p) ≫ s) t ∈ V i
      rw [hb,ha]
      change (base ≫ e.hom).left t ∈ (pullback.fst Z.hom (goodOpenSpec R K) ⁻¹ᵁ V i)
      rw [hV]
      change ((base ≫ e.hom) ≫ e.inv).left t ∈ U i
      rw [Category.assoc,Iso.hom_inv_id,Category.comp_id]
      rw [Scheme.Opens.range_ι] at hi
      exact hi ⟨t,rfl⟩
    refine ⟨IsOpenImmersion.lift _ _ hr,?_,?_⟩
    · rw [← Category.assoc,IsOpenImmersion.lift_fac,hb]
    · rw [IsOpenImmersion.lift_fac,ht]
      exact hg'
  · intro y hy
    apply back
    rw [Category.assoc,← hp.w,← Category.assoc _ p,Category.assoc y A.ι,hy,hw]

#print axioms descendFiberPatch
end Q484.HeightFull
