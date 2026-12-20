import Q484.HeightFull.MarkedUnitChartBaseChange

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K I : Type} [Field K]
    {B T : Over (Spec (CommRingCat.of K))} [GrpObj B] [GrpObj T]
    [IsCommMonObj B] [IsCommMonObj T]
    {U : I → Over (Spec (CommRingCat.of K))}
    (incl : ∀ i, U i ⟶ B) [∀ i, IsOpenImmersion (incl i).left]
    (s : ∀ i, U i ⟶ T) (idx : B.left → I)
    (cover : ∀ x, x ∈ Set.range (incl (idx x)).left)

include cover s in
theorem markedChartChoice {F : Type} [Field F] (f : Spec (.of F) ⟶ Spec (.of K)) :
    ∃ S : schemePoints B (Over.mk f) → schemePoints T (Over.mk f),
      ∀ b, let i := idx (b.toMul.left (⊥ : PrimeSpectrum F))
           ∃ u : Over.mk f ⟶ U i, u ≫ incl i = b.toMul ∧ u ≫ s i = (S b).toMul := by
  have one (b : schemePoints B (Over.mk f)) :
      let i := idx (b.toMul.left (⊥ : PrimeSpectrum F))
      ∃ u : Over.mk f ⟶ U i, u ≫ incl i = b.toMul := by
    intro i
    have hr : Set.range b.toMul.left ⊆ Set.range (incl i).left := by
      rintro _ ⟨x,rfl⟩
      rw [Subsingleton.elim (α := PrimeSpectrum F) x ⊥]
      exact cover _
    let v := IsOpenImmersion.lift (incl i).left b.toMul.left hr
    have hv : v ≫ (incl i).left = b.toMul.left := IsOpenImmersion.lift_fac _ _ _
    have h : v ≫ (U i).hom = f := by
      rw [← Over.w (incl i),← Category.assoc,hv]
      exact Over.w b.toMul
    exact ⟨Over.homMk v h,Over.OverMorphism.ext hv⟩
  choose u hu using one
  exact ⟨fun b => Additive.ofMul (u b ≫ s _),fun b => ⟨u b,hu b,rfl⟩⟩

include cover s in
theorem markedChartChoices (π : T ⟶ B) (hs : ∀ i, s i ≫ π = incl i) [∀ i, Mono (incl i)] :
    ∃ (S₀ : schemePoints B (Over.mk (𝟙 (Spec (.of K)))) →
        schemePoints T (Over.mk (𝟙 (Spec (.of K)))))
      (S : ∀ (F : Type) [Field F] [Algebra K F], schemePoints B (Over.mk (fieldSpecMap K F)) →
        schemePoints T (Over.mk (fieldSpecMap K F))),
      (∀ b, (S₀ b).toMul ≫ π = b.toMul) ∧
      ∀ (F : Type) [Field F] [Algebra K F],
        (∀ b, (S F b).toMul ≫ π = b.toMul) ∧
        ∀ b, restrictPoints T (fieldPointArrow K F) (S₀ b) =
          S F (restrictPoints B (fieldPointArrow K F) b) := by
  obtain ⟨S₀,h₀⟩ := markedChartChoice incl s idx cover (𝟙 (Spec (.of K)))
  choose S h using fun (F : Type) [Field F] [Algebra K F] =>
    markedChartChoice incl s idx cover (fieldSpecMap K F)
  refine ⟨S₀,S,?_,?_⟩
  · intro b
    obtain ⟨u,hu,ht⟩ := h₀ b
    rw [← ht,Category.assoc,hs,hu]
  intro F _ _
  constructor
  · intro b
    obtain ⟨u,hu,ht⟩ := h F b
    rw [← ht,Category.assoc,hs,hu]
  intro b
  let i := idx (b.toMul.left (⊥ : PrimeSpectrum K))
  apply markedChartBaseChange (incl i) (s i) S₀ (S F) b (h₀ b)
  have hf := h F (restrictPoints B (fieldPointArrow K F) b)
  have e : (restrictPoints B (fieldPointArrow K F) b).toMul.left (⊥ : PrimeSpectrum F) =
      b.toMul.left (⊥ : PrimeSpectrum K) := by
    change b.toMul.left ((fieldSpecMap K F) (⊥ : PrimeSpectrum F)) = _
    rw [Subsingleton.elim (α := PrimeSpectrum K) ((fieldSpecMap K F) (⊥ : PrimeSpectrum F)) ⊥]
  rw [e] at hf
  exact hf

#print axioms markedChartChoices
end Q484.HeightFull
