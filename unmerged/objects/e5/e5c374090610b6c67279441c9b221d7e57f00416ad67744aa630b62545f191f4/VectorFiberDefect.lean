import Q484.HeightFull.VectorSplitAdd
import Q484.JointCrystal.CurveFibreDescent
import Q484.Projection.TorsorSection
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.JointCrystal
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    (L : ∀ T : Over (Spec (.of K)), (Fin E.degree → Γ(T.left,⊤)) →+ (Fin E.degree → Γ(T.left,⊤)))
    (f : E.total ⟶ E.total) (hf : f ≫ E.projection = E.projection)
    (hL : ∀ T (x y : schemePoints E.total T) v, E.kernel T v = x - y →
      Additive.ofMul (x.toMul ≫ f) - Additive.ofMul (y.toMul ≫ f) = E.kernel T (L T v))

private theorem fiberSections :
    ∀ a : A.variety.left, ∃ V : A.variety.left.Opens, a ∈ V ∧
      ∃ s : openSource A.variety V ⟶ E.total, s ≫ E.projection = openArrow A.variety V := by
  intro a
  have h : a ∈ ⨆ V : A.variety.left.affineOpens, V.1 := by
    rw [iSup_affineOpens_eq_top]; trivial
  obtain ⟨V,hV⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  haveI : IsAffine (openSource A.variety V.1).left := V.2
  exact ⟨V.1,hV,Q484.Projection.affineLift E (openArrow A.variety V.1)⟩

private noncomputable def fiberDiff {T : Over (Spec (.of K))} (a b : T ⟶ E.total) :
    schemePoints E.total T :=
  Additive.ofMul ((a*b) ≫ f) - (Additive.ofMul (a ≫ f) + Additive.ofMul (b ≫ f))

private theorem fiberDiffPull {T : Over (Spec (.of K))} (a b : T ⟶ E.total) :
    restrictPoints E.total (prod.lift a b) (fiberDiff E f prod.fst prod.snd) =
      fiberDiff E f a b := by
  unfold fiberDiff
  rw [map_sub,map_add]
  change Additive.ofMul (prod.lift a b ≫ (prod.fst * prod.snd) ≫ f) -
    (Additive.ofMul (prod.lift a b ≫ prod.fst ≫ f) +
      Additive.ofMul (prod.lift a b ≫ prod.snd ≫ f)) = _
  rw [← Category.assoc,MonObj.comp_mul,prod.lift_fst,prod.lift_snd,prod.lift_fst_assoc,prod.lift_snd_assoc]

include hL in
private theorem fiberDesc :
    ∃ δ : A.variety ⨯ A.variety ⟶ E.total,
      prod.map E.projection E.projection ≫ δ = (fiberDiff E f prod.fst prod.snd).toMul := by
  apply curveFibreDescent E.projection (fiberSections E)
  intro T a b c d ha hb
  have lift (x y : T ⟶ E.total) (h : x ≫ E.projection = y ≫ E.projection) :
      ∃ v, E.kernel T v = Additive.ofMul x - Additive.ofMul y := by
    change Additive.ofMul x - Additive.ofMul y ∈ (E.kernel T).range
    rw [← E.project_kernel,AddMonoidHom.mem_ker,map_sub,sub_eq_zero]
    exact congrArg Additive.ofMul h
  obtain ⟨v,hv⟩ := lift a c ha
  obtain ⟨w,hw⟩ := lift b d hb
  have hvw : E.kernel T (v+w) = Additive.ofMul (a*b) - Additive.ofMul (c*d) := by
    rw [map_add,hv,hw]
    change _ = (Additive.ofMul a + Additive.ofMul b) - (Additive.ofMul c + Additive.ofMul d)
    abel
  have h := hL T _ _ _ hvw
  rw [map_add,map_add,← hL T _ _ _ hv,← hL T _ _ _ hw] at h
  apply Additive.ofMul.injective
  change restrictPoints E.total (prod.lift a b) (fiberDiff E f prod.fst prod.snd) =
    restrictPoints E.total (prod.lift c d) (fiberDiff E f prod.fst prod.snd)
  rw [fiberDiffPull,fiberDiffPull]
  unfold fiberDiff
  rw [← add_sub_add_comm] at h
  change Additive.ofMul ((a*b) ≫ f) - Additive.ofMul ((c*d) ≫ f) =
    (Additive.ofMul (a ≫ f) + Additive.ofMul (b ≫ f)) -
    (Additive.ofMul (c ≫ f) + Additive.ofMul (d ≫ f)) at h
  rw [sub_eq_iff_eq_add.mp h]
  abel

include hf hL in
private theorem fiberConstant (T : Over (Spec (.of K))) (a b : T ⟶ E.total) :
    fiberDiff E f a b = fiberDiff E f (1 : T ⟶ E.total) 1 := by
  obtain ⟨δ,hd⟩ := fiberDesc E L f hL
  let p := prod.map E.projection E.projection
  haveI : EffectiveEpi p.left := curveProductEpi E.projection (fiberSections E)
  have hδ : Additive.ofMul δ ∈ (E.project _).ker := by
    rw [AddMonoidHom.mem_ker]
    apply Additive.toMul.injective
    change δ ≫ E.projection = 1
    apply Over.OverMorphism.ext
    apply (cancel_epi p.left).mp
    suffices q : p ≫ δ ≫ E.projection = p ≫ 1 from congrArg (fun m => m.left) q
    rw [← Category.assoc,show p ≫ δ = _ from hd,MonObj.comp_one]
    apply Additive.ofMul.injective
    change E.project _ (fiberDiff E f prod.fst prod.snd) = 0
    unfold fiberDiff
    rw [map_sub,map_add,sub_eq_zero]
    change Additive.ofMul (((prod.fst * prod.snd) ≫ f) ≫ E.projection) =
      Additive.ofMul ((prod.fst ≫ f) ≫ E.projection) + Additive.ofMul ((prod.snd ≫ f) ≫ E.projection)
    simp only [Category.assoc,hf]
    exact map_add (E.project _) (Additive.ofMul prod.fst) (Additive.ofMul prod.snd)
  rw [E.project_kernel] at hδ
  obtain ⟨v,hv⟩ := hδ
  have factor (x y : T ⟶ E.total) : fiberDiff E f x y =
      restrictPoints E.total (prod.lift x y ≫ p) (E.kernel _ v) := by
    rw [hv,← fiberDiffPull E f x y]
    apply Additive.toMul.injective
    change prod.lift x y ≫ (fiberDiff E f prod.fst prod.snd).toMul =
      (prod.lift x y ≫ p) ≫ δ
    rw [Category.assoc,show p ≫ δ = _ from hd]
  rw [factor,factor 1 1,E.natural,E.natural]
  apply congrArg (E.kernel T)
  funext i
  obtain ⟨k,hk⟩ := vectorProductConstant A (v i)
  rw [hk]
  have ce (q : T ⟶ A.variety ⨯ A.variety) :
      q.left.appTop (baseConstant (A.variety ⨯ A.variety) k) = baseConstant T k := by
    change (q.left ≫ (A.variety ⨯ A.variety).hom).appTop ((Scheme.ΓSpecIso (.of K)).inv k) = _
    rw [Over.w]
    rfl
  rw [ce,ce]

include hf hL in
theorem vectorFiberDefect :
    ∃ g : E.total ⟶ E.total, IsMonHom g ∧ g ≫ E.projection = E.projection ∧
      ∀ T v, (E.kernel T v).toMul ≫ g = (E.kernel T (L T v)).toMul := by
  let g := f / ((1 : E.total ⟶ E.total) ≫ f)
  have eval (T : Over (Spec (.of K))) (x : T ⟶ E.total) :
      Additive.ofMul (x ≫ g) =
        Additive.ofMul (x ≫ f) - Additive.ofMul ((1 : T ⟶ E.total) ≫ f) := by
    change restrictPoints E.total x (Additive.ofMul f -
      Additive.ofMul ((1 : E.total ⟶ E.total) ≫ f)) = _
    rw [map_sub]
    change Additive.ofMul (x ≫ f) - Additive.ofMul (x ≫ 1 ≫ f) = _
    rw [← Category.assoc,MonObj.comp_one]
  refine ⟨g,?_,?_,?_⟩
  · apply isMonHom_of_additive
    intro T x y
    have h := fiberConstant E L f hf hL T x.toMul y.toMul
    unfold fiberDiff at h
    rw [one_mul] at h
    apply Additive.ofMul.injective
    change Additive.ofMul ((x.toMul*y.toMul) ≫ g) =
      Additive.ofMul (x.toMul ≫ g) + Additive.ofMul (y.toMul ≫ g)
    rw [eval,eval,eval,sub_eq_iff_eq_add.mp h]
    abel
  · have h := map_sub (E.project E.total) (Additive.ofMul f)
      (Additive.ofMul ((1 : E.total ⟶ E.total) ≫ f))
    change Additive.ofMul (g ≫ E.projection) = Additive.ofMul (f ≫ E.projection) -
      Additive.ofMul ((1 ≫ f) ≫ E.projection) at h
    rw [Category.assoc,hf] at h
    have hz : Additive.ofMul ((1 : E.total ⟶ E.total) ≫ E.projection) = 0 :=
      map_zero (E.project E.total)
    rw [hz,sub_zero] at h
    exact Additive.ofMul.injective h
  · intro T v
    apply Additive.ofMul.injective
    rw [eval]
    exact hL T (E.kernel T v) 0 v (sub_zero _).symm

#print axioms vectorFiberDefect
end Q484.HeightFull






