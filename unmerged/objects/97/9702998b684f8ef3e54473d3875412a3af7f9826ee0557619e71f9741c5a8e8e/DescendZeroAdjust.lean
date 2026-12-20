import Q484.HeightFull.LineKernel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {S : Scheme.{0}} {G B : Over S} [GrpObj G] [GrpObj B]
  (π : G ⟶ B) [IsMonHom π]

theorem descendZeroAdjust (U : B.left.Opens) (sec : U.toScheme ⟶ G.left)
    (hsec : sec ≫ π.left = U.ι) :
    ∃ s : U.toScheme ⟶ G.left, s ≫ π.left = U.ι ∧
      (∀ l : S ⟶ U.toScheme, l ≫ U.ι = (1 : Over.mk (𝟙 S) ⟶ B).left →
        l ≫ s = (1 : Over.mk (𝟙 S) ⟶ G).left) ∧
      ((¬ ∃ l : S ⟶ U.toScheme, l ≫ U.ι = (1 : Over.mk (𝟙 S) ⟶ B).left) → s = sec) := by
  by_cases h : ∃ l : S ⟶ U.toScheme, l ≫ U.ι = (1 : Over.mk (𝟙 S) ⟶ B).left
  · obtain ⟨l,hl⟩ := h
    let W := Over.mk (U.ι ≫ B.hom)
    let g : W ⟶ G := Over.homMk sec (by
      rw [← Over.w π, ← Category.assoc, hsec]; rfl)
    let z : Over.mk (𝟙 S) ⟶ W := Over.homMk l (by
      change l ≫ U.ι ≫ B.hom = 𝟙 S
      rw [← Category.assoc, hl, Over.w]; rfl)
    have he : (z ≫ g) ≫ π = 1 := by
      apply Over.OverMorphism.ext
      change (l ≫ sec) ≫ π.left = (1 : Over.mk (𝟙 S) ⟶ B).left
      rw [Category.assoc, hsec, hl]
    let a := g * (lineBase W ≫ (z ≫ g)⁻¹)
    have ha : a ≫ π = g ≫ π := by
      unfold a
      rw [MonObj.mul_comp, Category.assoc (lineBase W), GrpObj.inv_comp, he,
        inv_one, MonObj.comp_one, mul_one]
    have hz : z ≫ a = 1 := by
      unfold a
      rw [MonObj.comp_mul, ← Category.assoc z (lineBase W),
        lineBase_unique (z ≫ lineBase W) (𝟙 _), Category.id_comp, mul_inv_cancel]
    refine ⟨a.left, ?_, ?_, fun hn => (hn ⟨l,hl⟩).elim⟩
    · exact (congrArg (fun f => Over.Hom.left f) ha).trans hsec
    · intro r hr
      have eq : r = l := (cancel_mono U.ι).mp (hr.trans hl.symm)
      subst r
      exact congrArg (fun f => Over.Hom.left f) hz
  · exact ⟨sec,hsec,fun l hl => (h ⟨l,hl⟩).elim,fun _ => rfl⟩

theorem descendZeroAdjustAll {I : Type} (U : I → B.left.Opens)
    (sec : ∀ i, (U i).toScheme ⟶ G.left) (hsec : ∀ i, sec i ≫ π.left = (U i).ι) :
    ∃ s : ∀ i, (U i).toScheme ⟶ G.left, (∀ i, s i ≫ π.left = (U i).ι) ∧
      ∀ i (l : S ⟶ (U i).toScheme), l ≫ (U i).ι = (1 : Over.mk (𝟙 S) ⟶ B).left →
        l ≫ s i = (1 : Over.mk (𝟙 S) ⟶ G).left := by
  choose s hs using fun i => descendZeroAdjust π (U i) (sec i) (hsec i)
  exact ⟨s,fun i => (hs i).1,fun i => (hs i).2.1⟩

#print axioms descendZeroAdjust
#print axioms descendZeroAdjustAll
end Q484.HeightFull
