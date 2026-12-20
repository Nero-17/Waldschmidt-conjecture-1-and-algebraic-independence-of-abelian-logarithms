import Q484.SingleCrystal.WindowLineSections
import Q484.HeightFull.ActionPolarKernel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Geometry Q484.Height Q484.Height.IntegralTorus Q484.JointCrystal
open Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {K : Type} [CommRing K] {T B D S : Over (Spec (.of K))} [GrpObj T] [GrpObj B]

private theorem trivialSquare (π : T ⟶ B) [IsMonHom π] (inc : D ⟶ T) [Mono inc]
    (zero : inc ≫ π = 1)
    (ker : ∀ U (a : U ⟶ T), a ≫ π = 1 → ∃ b, b ≫ inc = a)
    (u : S ⟶ B) (s : S ⟶ T) (hs : s ≫ π = u) :
    IsPullback (pullback.fst (lineBase S) (lineBase D))
      ((pullback.fst (lineBase S) (lineBase D) ≫ s) *
        (pullback.snd (lineBase S) (lineBase D) ≫ inc)) u π := by
  let p := pullback.fst (lineBase S) (lineBase D)
  let q := pullback.snd (lineBase S) (lineBase D)
  have h : p ≫ u = ((p ≫ s) * (q ≫ inc)) ≫ π := by
    rw [MonObj.mul_comp, Category.assoc, Category.assoc, hs, zero, MonObj.comp_one, mul_one]
  have lift (c : PullbackCone u π) : ∃ l : c.pt ⟶ pullback (lineBase S) (lineBase D),
      l ≫ p = c.fst ∧ l ≫ ((p ≫ s) * (q ≫ inc)) = c.snd := by
    obtain ⟨b,hb⟩ := ker c.pt ((c.fst ≫ s)⁻¹ * c.snd) (by
      rw [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, hs, c.condition, inv_mul_cancel])
    refine ⟨pullback.lift c.fst b (lineBase_unique _ _),pullback.lift_fst _ _ _,?_⟩
    rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc _ q]
    simp only [p,q,pullback.lift_fst,pullback.lift_snd,hb,mul_inv_cancel_left]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk h (fun c => (lift c).choose)
    (fun c => (lift c).choose_spec.1) (fun c => (lift c).choose_spec.2) ?_)
  intro c l hl hr
  have he := hl.trans (lift c).choose_spec.1.symm
  apply pullback.hom_ext he
  apply (cancel_mono inc).mp
  have eq := hr.trans (lift c).choose_spec.2.symm
  rw [MonObj.comp_mul,MonObj.comp_mul,← Category.assoc,← Category.assoc _ p s,he] at eq
  simpa only [Category.assoc] using mul_left_cancel eq


private noncomputable abbrev flatSource (A : Over (Spec (.of K))) (U : A.left.Opens) :
    Over (Spec (.of K)) := Over.mk (U.ι ≫ A.hom)

private noncomputable def flatArrow (A : Over (Spec (.of K))) (U : A.left.Opens) : flatSource A U ⟶ A :=
  Over.homMk U.ι rfl

private theorem localProperty (W : MorphismProperty Scheme.{0})
    [W.IsStableUnderBaseChange] [W.RespectsIso] [IsZariskiLocalAtTarget W]
    (π : T ⟶ B) [IsMonHom π] (inc : D ⟶ T) [Mono inc]
    (zero : inc ≫ π = 1)
    (ker : ∀ U (a : U ⟶ T), a ≫ π = 1 → ∃ b, b ≫ inc = a)
    (sections : ∀ y : B.left, ∃ U : B.left.Opens, y ∈ U ∧
      ∃ s : flatSource B U ⟶ T, s ≫ π = flatArrow B U)
    (hD : W D.hom) : W π.left := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := W)
  intro y
  obtain ⟨U,hy,s,hs⟩ := sections y
  refine ⟨U,hy,?_⟩
  let P := pullback.fst (lineBase (flatSource B U)) (lineBase D)
  have hP : W P.left :=
    MorphismProperty.of_isPullback (P := W)
      (((IsPullback.of_hasPullback (lineBase (flatSource B U)) (lineBase D)).map
        (Over.forget _)).flip) hD
  have h := (trivialSquare π inc zero ker _ s hs).map (Over.forget _)
  let e := h.isoPullback ≪≫ (isPullback_morphismRestrict π.left U).isoPullback.symm
  have he : e.hom ≫ (π.left ∣_ U) = P.left := by
    unfold e
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc,
      (isPullback_morphismRestrict π.left U).isoPullback_inv_fst]
    exact h.isoPullback_hom_fst
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := W) e.hom, he]
  exact hP

theorem descendFlat [Flat B.hom] [Flat D.hom]
    (π : T ⟶ B) [IsMonHom π] (inc : D ⟶ T) [Mono inc]
    (zero : inc ≫ π = 1)
    (ker : ∀ U (a : U ⟶ T), a ≫ π = 1 → ∃ b, b ≫ inc = a)
    {I : Type} (V : I → B.left.Opens) (cover : ∀ y : B.left, ∃ i, y ∈ V i)
    (lift : ∀ i, (V i).toScheme ⟶ T.left)
    (sections : ∀ i, lift i ≫ π.left = (V i).ι) : Flat T.hom := by
  haveI : Flat π.left := by
    apply localProperty (@Flat) π inc zero ker _ (inferInstanceAs (Flat D.hom))
    intro y
    obtain ⟨i, hi⟩ := cover y
    have h : lift i ≫ T.hom = (V i).ι ≫ B.hom := by
      rw [← Over.w π, ← Category.assoc, sections]
    exact ⟨V i, hi, Over.homMk (lift i) h, Over.OverMorphism.ext (sections i)⟩
  rw [← Over.w π]
  infer_instance

#print axioms descendFlat
end Q484.HeightFull
