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

theorem markedOpenSurj [Infinite H] (π : T ⟶ B) (incl : U ⟶ B) [IsOpenImmersion incl.left]
    (s : U ⟶ T) (hs : s ≫ π = incl)
    (p : V →+ H) (hp : ∀ y, (p y).toMul = y.toMul ≫ π)
    (bad : Set H) (finite : bad.Finite)
    (cover : ∀ a, a ∉ bad → a.toMul.left (⊥ : PrimeSpectrum F) ∈ Set.range incl.left) :
    Function.Surjective p := by
  have one (a : H) (ha : a ∉ bad) : ∃ y, p y = a := by
    have hr : Set.range a.toMul.left ⊆ Set.range incl.left := by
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
    refine ⟨Additive.ofMul (u ≫ s),?_⟩
    apply Additive.toMul.injective
    rw [hp]
    change (u ≫ s) ≫ π = a.toMul
    rw [Category.assoc,hs,hu]
  intro x
  obtain ⟨a,ha⟩ := (finite.union (finite.image (fun z => z-x))).exists_notMem
  obtain ⟨u,hu⟩ := one a (fun h => ha (.inl h))
  obtain ⟨v,hv⟩ := one (a+x) (fun h => ha (.inr ⟨_,h,add_sub_cancel_right a x⟩))
  exact ⟨v-u,by rw [map_sub,hv,hu,add_sub_cancel_left]⟩

#print axioms markedOpenSurj
end Q484.HeightFull
