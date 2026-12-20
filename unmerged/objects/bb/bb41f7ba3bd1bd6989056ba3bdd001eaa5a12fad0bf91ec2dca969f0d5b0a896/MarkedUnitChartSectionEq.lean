import Q484.Geometry.Points
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra K ℂ]
    {B T U : Over (Spec (CommRingCat.of K))} [GrpObj B] [GrpObj T]
    [IsCommMonObj B] [IsCommMonObj T]
local notation "E" => schemePoints B (Over.mk (fieldSpecMap K ℂ))
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))
local notation "H" => schemePoints B (Over.mk (fieldSpecMap K F))

theorem markedChartSectionEq {A : Type} [AddCommGroup A]
    (α : Over.mk (fieldSpecMap K ℂ) ⟶ Over.mk (fieldSpecMap K F))
    (incl : U ⟶ B) (s : U ⟶ T) (φ : H →+ A) (baseMap : A →+ E)
    (base : ∀ a, baseMap (φ a) = restrictPoints B α a)
    (sec : E → G) (chart : ∀ u : Over.mk (fieldSpecMap K ℂ) ⟶ U,
      sec (Additive.ofMul (u ≫ incl)) = Additive.ofMul (u ≫ s))
    (bad : Set H) :
    ∀ a, a ∉ bad → ∀ u : Over.mk (fieldSpecMap K F) ⟶ U, u ≫ incl = a.toMul →
      restrictPoints T α (Additive.ofMul (u ≫ s)) = sec (baseMap (φ a)) := by
  intro a _ u hu
  rw [base]
  change Additive.ofMul (α ≫ u ≫ s) = sec (Additive.ofMul (α ≫ a.toMul))
  rw [← hu,← Category.assoc,← Category.assoc,chart]

theorem markedChartSectionChoice (π : T ⟶ B) (incl : U ⟶ B) [IsOpenImmersion incl.left]
    (s : U ⟶ T) (hs : s ≫ π = incl) (pC : G →+ E)
    (hp : ∀ y, (pC y).toMul = y.toMul ≫ π) (surj : Function.Surjective pC) :
    ∃ sec : E → G, (∀ a, pC (sec a) = a) ∧
      ∀ u : Over.mk (fieldSpecMap K ℂ) ⟶ U,
        sec (Additive.ofMul (u ≫ incl)) = Additive.ofMul (u ≫ s) := by
  classical
  have pick (a : E) : ∃ y : G, pC y = a ∧
      ∀ u : Over.mk (fieldSpecMap K ℂ) ⟶ U, u ≫ incl = a.toMul →
        y = Additive.ofMul (u ≫ s) := by
    by_cases h : ∃ u : Over.mk (fieldSpecMap K ℂ) ⟶ U, u ≫ incl = a.toMul
    · obtain ⟨u,hu⟩ := h
      refine ⟨Additive.ofMul (u ≫ s),?_,?_⟩
      · apply Additive.toMul.injective
        rw [hp]
        change (u ≫ s) ≫ π = a.toMul
        rw [Category.assoc,hs,hu]
      · intro v hv
        have e : u = v := by
          apply Over.OverMorphism.ext
          apply (cancel_mono incl.left).mp
          exact congrArg (fun f => f.left) (hu.trans hv.symm)
        rw [e]
    · obtain ⟨y,hy⟩ := surj a
      exact ⟨y,hy,fun u hu => (h ⟨u,hu⟩).elim⟩
  choose sec he hc using pick
  exact ⟨sec,he,fun u => hc _ u rfl⟩

#print axioms markedChartSectionEq
#print axioms markedChartSectionChoice
end Q484.HeightFull
