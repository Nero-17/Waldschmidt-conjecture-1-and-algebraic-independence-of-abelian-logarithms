import Q484.HeightFull.MarkedUnitChartChoice

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1800000
variable {K F V : Type} [Field K] [Field F] [Zero V]
    {B T U : Over (Spec (CommRingCat.of K))} [GrpObj B] [GrpObj T]
    [IsCommMonObj B] [IsCommMonObj T]
    {f : Spec (.of F) ⟶ Spec (.of K)}
    (π : T ⟶ B) (incl : U ⟶ B) (s : U ⟶ T)
    (hs : s ≫ π = incl)
    (p : schemePoints T (Over.mk f) →+ schemePoints B (Over.mk f))
    (hp : ∀ y, (p y).toMul = y.toMul ≫ π)
    (r : schemePoints T (Over.mk f) → V)
    (S : schemePoints B (Over.mk f) → schemePoints T (Over.mk f))
    (unique : ∀ a y, p y = a → r y = 0 → y = S a)
    (zero : ∀ u : Over.mk f ⟶ U, r (Additive.ofMul (u ≫ s)) = 0)

include hs hp unique zero in
theorem markedChartNormalize (b : schemePoints B (Over.mk f))
    (u : Over.mk f ⟶ U) (hu : u ≫ incl = b.toMul) :
    u ≫ s = (S b).toMul := by
  apply congrArg Additive.toMul (unique b (Additive.ofMul (u ≫ s)) _ (zero u))
  apply Additive.toMul.injective
  rw [hp]
  change (u ≫ s) ≫ π = b.toMul
  rw [Category.assoc,hs,hu]

include hs hp unique zero in
theorem markedChartNormalizeOpen [IsOpenImmersion incl.left] (b : schemePoints B (Over.mk f))
    (hb : b.toMul.left (⊥ : PrimeSpectrum F) ∈ Set.range incl.left) :
    ∃ u : Over.mk f ⟶ U, u ≫ incl = b.toMul ∧ u ≫ s = (S b).toMul := by
  have hr : Set.range b.toMul.left ⊆ Set.range incl.left := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum F) x ⊥]
    exact hb
  let v := IsOpenImmersion.lift incl.left b.toMul.left hr
  have hv : v ≫ incl.left = b.toMul.left := IsOpenImmersion.lift_fac _ _ _
  have h : v ≫ U.hom = f := by
    rw [← Over.w incl,← Category.assoc,hv]
    exact Over.w b.toMul
  let u : Over.mk f ⟶ U := Over.homMk v h
  have hu : u ≫ incl = b.toMul := Over.OverMorphism.ext hv
  exact ⟨u,hu,markedChartNormalize π incl s hs p hp r S unique zero b u hu⟩

#print axioms markedChartNormalizeOpen
end Q484.HeightFull
