import Q484.HeightFull.MarkedUnitChartChoice

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1800000
variable {K F : Type} [Field K] [Field F]
    {B T U : Over (Spec (CommRingCat.of K))} [GrpObj B] [GrpObj T]
    [IsCommMonObj B] [IsCommMonObj T]
    {f : Spec (.of F) ⟶ Spec (.of K)}
local notation "H" => schemePoints B (Over.mk f)
local notation "V" => schemePoints T (Over.mk f)

theorem markedOpenSectionLaw (π : T ⟶ B) (incl : U ⟶ B) [IsOpenImmersion incl.left]
    (s : U ⟶ T) (hs : s ≫ π = incl)
    (p : V →+ H) (hp : ∀ y, (p y).toMul = y.toMul ≫ π)
    (good : H → Prop) (surj : Function.Surjective p)
    (cover : ∀ a, good a → a.toMul.left (⊥ : PrimeSpectrum F) ∈ Set.range incl.left)
    (defect : H → H → V)
    (law : ∀ a b, good a → good b → good (a+b) →
      ∀ u v w : Over.mk f ⟶ U, u ≫ incl = a.toMul → v ≫ incl = b.toMul →
        w ≫ incl = (a+b).toMul →
        (Additive.ofMul (u ≫ s) : V) + Additive.ofMul (v ≫ s) - Additive.ofMul (w ≫ s) = defect a b) :
    ∃ S : H → V, (∀ a, p (S a) = a) ∧
      (∀ a, good a → ∃ u : Over.mk f ⟶ U, u ≫ incl = a.toMul ∧ u ≫ s = (S a).toMul) ∧
      ∀ a b, good a → good b → good (a+b) → S a + S b - S (a+b) = defect a b := by
  classical
  have one (a : H) : ∃ y : V, p y = a ∧
      (good a → ∃ u : Over.mk f ⟶ U, u ≫ incl = a.toMul ∧ u ≫ s = y.toMul) := by
    by_cases ha : good a
    · have hr : Set.range a.toMul.left ⊆ Set.range incl.left := by
        rintro _ ⟨x,rfl⟩
        rw [Subsingleton.elim (α := PrimeSpectrum F) x ⊥]
        exact cover a ha
      let v := IsOpenImmersion.lift incl.left a.toMul.left hr
      have hv : v ≫ incl.left = a.toMul.left := IsOpenImmersion.lift_fac _ _ _
      have h : v ≫ U.hom = f := by
        rw [← Over.w incl,← Category.assoc,hv]
        exact Over.w a.toMul
      let u : Over.mk f ⟶ U := Over.homMk v h
      have hu : u ≫ incl = a.toMul := Over.OverMorphism.ext hv
      refine ⟨Additive.ofMul (u ≫ s),?_,fun _ => ⟨u,hu,rfl⟩⟩
      apply Additive.toMul.injective
      rw [hp]
      change (u ≫ s) ≫ π = a.toMul
      rw [Category.assoc,hs,hu]
    obtain ⟨y,hy⟩ := surj a
    exact ⟨y,hy,fun h => (ha h).elim⟩
  choose S hS hchart using one
  refine ⟨S,hS,hchart,?_⟩
  intro a b ha hb hc
  obtain ⟨u,hu,eu⟩ := hchart a ha
  obtain ⟨v,hv,ev⟩ := hchart b hb
  obtain ⟨w,hw,ew⟩ := hchart (a+b) hc
  have e := law a b ha hb hc u v w hu hv hw
  rw [eu,ev,ew] at e
  exact e

#print axioms markedOpenSectionLaw
end Q484.HeightFull

