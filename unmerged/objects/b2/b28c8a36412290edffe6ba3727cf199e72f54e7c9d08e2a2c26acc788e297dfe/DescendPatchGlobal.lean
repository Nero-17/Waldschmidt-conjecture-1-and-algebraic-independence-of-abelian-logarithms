import Q484.HeightFull.DescendGlueFiberCompare
import Q484.HeightFull.DescendGlueOver
import Q484.HeightFull.DescendFiberPatch
open scoped CategoryTheory.MonObj
open Q484.Height Q484.Height.IntegralTorus Q484.Geometry Q484.JointCrystal
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {P S : Scheme.{0}} (p : P ⟶ S) {J : Type} (U : J → S.Opens)

variable (t : ∀ i j, (descendDouble p U i j).toScheme ⟶ (descendDouble p U j i).toScheme)
  (overBase : ∀ i j, t i j ≫ (descendDouble p U j i).ι ≫ p =
    (descendDouble p U i j).ι ≫ p)
  (diagonal : ∀ i, t i i = 𝟙 _)
  (inverse : ∀ i j, t i j ≫ t j i = 𝟙 _)
  (law : ∀ {W : Scheme.{0}} (i j k : J)
    (a : W ⟶ (descendDouble p U i j).toScheme)
    (b : W ⟶ (descendDouble p U i k).toScheme)
    (c : W ⟶ (descendDouble p U j k).toScheme),
    a ≫ (descendDouble p U i j).ι = b ≫ (descendDouble p U i k).ι →
    c ≫ (descendDouble p U j k).ι = a ≫ t i j ≫ (descendDouble p U j i).ι →
    c ≫ t j k ≫ (descendDouble p U k j).ι = b ≫ t i k ≫ (descendDouble p U k i).ι)

theorem descendPatchGlobal {R K L : Type} [CommRing R] [Field K] [NumberField K] [Algebra R K]
    {G B : Over (Spec (.of K))} [GrpObj G] [GrpObj B] {π : G ⟶ B}
    [IsMonHom π] {c : schemeTorus K L ⟶ G} (ker : IsPullback c (lineBase _) π 1)
    (O : J → B.left.Opens) (sec : ∀ i, (O i).toScheme ⟶ G.left)
    (Z : Over (Spec (.of R))) (e : B ≅ (Over.pullback (goodOpenSpec R K)).obj Z)
    (m : actionRankIndex K) (β : Spec (.of (actionRankRing m)) ⟶ Spec (.of R))
    (u : S ⟶ Spec (.of (actionRankRing m))) (s : S ⟶ Z.left)
    (q : P ⟶ (schemeTorus R L).left) (hp : IsPullback p q (s ≫ Z.hom) (schemeTorus R L).hom)
    (V : J → Z.left.Opens) (hU : U = fun i => s ⁻¹ᵁ V i)
    (hV : ∀ i, (pullback.fst Z.hom (goodOpenSpec R K)) ⁻¹ᵁ V i = e.inv.left ⁻¹ᵁ O i)
    (hsec : ∀ i, sec i ≫ π.left = (O i).ι) (cover : ∀ x : B.left, ∃ i, x ∈ O i)
    (b : B.left ⟶ S) (bu : b ≫ u = B.hom ≫ descendTailBase m)
    (bs : b ≫ s = e.hom.left ≫ pullback.fst Z.hom (goodOpenSpec R K))
    (A : J → J → Z.left.Opens)
    (d : ∀ i j, pullback β (descendStageX Z.hom (schemeTorus R L).hom (A i j)) ⟶
      pullback β (descendStageX Z.hom (schemeTorus R L).hom (A i j)))
    (edges : ∀ i j, descendEdgeProof c O sec Z e m β (A i j) i j (d i j))
    (graph : ∀ {T : Scheme.{0}} (i j : J) (l : T ⟶ (descendDouble p U i j).toScheme),
      let f := l ≫ (descendDouble p U i j).ι
      descendActionGraph β Z.hom (schemeTorus R L).hom (A i j) (d i j) (f ≫ p ≫ u)
        (f ≫ p ≫ s) (f ≫ q) (l ≫ t i j ≫ (descendDouble p U j i).ι ≫ q)) :
    let D := (descendProductAtlas p U t overBase diagonal inverse law).glue
    ∀ proj : D.glued ⟶ S, (∀ j : J, IsPullback (p ∣_ U j) (D.ι j) (U j).ι proj) →
      ∃ iso : G.left ≅ pullback b proj, iso.hom ≫ pullback.fst b proj = π.left := by
  subst U
  let F := fun i => s ⁻¹ᵁ V i
  intro D proj charts
  let Rel := fun (W : Over (Spec (.of K))) (x : W ⟶ G) (y : W.left ⟶ D.glued) =>
    ∃ (i : J) (l : W.left ⟶ (descendPatch p F i).toScheme),
      l ≫ D.ι i = y ∧ l ≫ (descendPatch p F i).ι ≫ p = (x ≫ π).left ≫ b ∧
      descendFiberValue c O sec (x ≫ π) i ((l ≫ (descendPatch p F i).ι) ≫ q) x
  have projEq (i : J) : D.ι i ≫ proj = (descendPatch p F i).ι ≫ p :=
    (charts i).w.symm.trans (morphismRestrict_ι p (F i))
  have hb {W : Over (Spec (.of K))} (a : W ⟶ B) :
      (a.left ≫ b) ≫ s = (a ≫ e.hom).left ≫ pullback.fst Z.hom (goodOpenSpec R K) := by
    rw [Category.assoc,bs,← Category.assoc]
    rfl
  refine descendGlueOver π b proj Rel ?_ ?_ ?_ O cover ?_ ?_
  · intro W T f x y h
    obtain ⟨i,l,rfl,hl,hx⟩ := h
    refine ⟨i,f.left ≫ l,Category.assoc _ _ _,?_,?_⟩
    · rw [Category.assoc,hl,Category.assoc f x π,← Category.assoc]
      rfl
    · have k := descendFiberPre hx f
      rw [← Category.assoc f x π,← Category.assoc f.left _ q,← Category.assoc f.left l] at k
      exact k
  · intro W x z y w h hx hz
    obtain ⟨i,l,rfl,hl,hx⟩ := hx
    obtain ⟨j,r,rfl,hr,hz⟩ := hz
    rw [← h] at hr hz
    rw [Category.assoc r] at hz
    have hl' : (l ≫ (descendPatch p F i).ι) ≫ p = (x ≫ π).left ≫ b :=
      (Category.assoc _ _ _).trans hl
    exact descendGlueFiberCompare p F t overBase diagonal inverse law ker O sec Z e m β u s q hp
      (A i j) i j (d i j) (edges i j) (graph i j) l r (hl.trans hr.symm) (x ≫ π)
      (by rw [← Category.assoc _ p,hl',Category.assoc,bu,← Category.assoc,Over.w])
      (by rw [← Category.assoc _ p,hl',hb]) x z hx hz
  · intro W x y h
    obtain ⟨i,l,rfl,hl,_⟩ := h
    rw [Category.assoc,projEq,hl]
  · intro W x i hi
    obtain ⟨l,hl,hx⟩ := (descendFiberPatch ker O sec hsec (x ≫ π) Z e V hV s p q hp
      _ (hb _) i hi).1 x rfl
    exact ⟨l ≫ D.ι i,i,l,rfl,hl,hx⟩
  · intro W a y i hi hy
    have hr : Set.range (a.left ≫ b) ⊆ Set.range (F i).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨w,rfl⟩
      change ((a.left ≫ b) ≫ s) w ∈ V i
      rw [hb]
      change (a ≫ e.hom).left w ∈ (pullback.fst Z.hom (goodOpenSpec R K) ⁻¹ᵁ V i)
      rw [hV]
      change ((a ≫ e.hom) ≫ e.inv).left w ∈ O i
      rw [Category.assoc,Iso.hom_inv_id,Category.comp_id]
      rw [Scheme.Opens.range_ι] at hi
      exact hi ⟨w,rfl⟩
    let l := IsOpenImmersion.lift _ _ hr
    have hl : l ≫ (F i).ι = y ≫ proj := (IsOpenImmersion.lift_fac _ _ hr).trans hy.symm
    let r := (charts i).lift l y hl
    have hri : r ≫ D.ι i = y := (charts i).lift_snd _ _ _
    have hrp : r ≫ (descendPatch p F i).ι ≫ p = a.left ≫ b := by
      rw [← projEq,← Category.assoc,hri,hy]
    obtain ⟨x,hx,hv⟩ := (descendFiberPatch ker O sec hsec a Z e V hV s p q hp
      _ (hb _) i hi).2 r hrp
    exact ⟨x,hx,i,r,hri,by rw [hx,hrp],by rw [hx]; exact hv⟩

#print axioms descendPatchGlobal
end
end Q484.HeightFull
