import Q484.HeightFull.VectorOpenInverseComplex
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] [Algebra K ℂ] (D : Over (Spec (.of K))) [LocallyOfFiniteType D.hom]

theorem atlasComplexLE (V W : D.left.Opens)
    (h : ∀ y : (Over.mk (fieldSpecMap K ℂ) ⟶ D), y.left (⊥ : PrimeSpectrum ℂ) ∈ V →
      y.left (⊥ : PrimeSpectrum ℂ) ∈ W) : V ≤ W := by
  intro x hx
  by_contra hn
  let f := D.hom
  let p := fieldSpecMap K ℂ
  let π := pullback.fst f p
  let q := pullback.snd f p
  haveI : LocallyOfFiniteType f := by unfold f; infer_instance
  haveI : JacobsonSpace ↥(pullback f p : Scheme) := LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨z,hz⟩ := (pullback.fst D.hom (fieldSpecMap K ℂ)).surjective x
  change π z = x at hz
  obtain ⟨a,⟨ha,hb⟩,hc⟩ := nonempty_inter_closedPoints
    (show ((π ⁻¹ᵁ V : Set (pullback f p : Scheme)) ∩ (π ⁻¹ᵁ W : Set (pullback f p : Scheme))ᶜ).Nonempty from
      ⟨z,show π z ∈ V from hz.symm ▸ hx,show π z ∉ W from hz.symm ▸ hn⟩)
    ((π ⁻¹ᵁ V).isOpen.isLocallyClosed.inter (π ⁻¹ᵁ W).isOpen.isClosed_compl.isLocallyClosed)
  let t := pointOfClosedPoint q a hc
  have ht : (t ≫ π) ≫ D.hom = p := by
    change (pointOfClosedPoint (pullback.snd f p) a hc ≫ pullback.fst f p) ≫ f = p
    rw [Category.assoc,pullback.condition,← Category.assoc,pointOfClosedPoint_comp,Category.id_comp]
  let y : (Over.mk (fieldSpecMap K ℂ) ⟶ D) := Over.homMk (t ≫ π) ht
  have he : y.left (⊥ : PrimeSpectrum ℂ) = π a :=
    congrArg π (pointOfClosedPoint_apply q a hc (⊥ : PrimeSpectrum ℂ))
  change π a ∉ W at hb
  exact hb (by rw [← he]; exact h y (by rw [he]; exact ha))

theorem fiveCover {P Q G : Type} [AddGroup G] (B : P → D.left.Opens) (C : Q → D.left.Opens)
    (f g : (Over.mk (fieldSpecMap K ℂ) ⟶ D) → G)
    (uuu : ∀ y, f y ≠ 0 → g y ≠ 0 → f y + g y ≠ 0 → ∃ k, y.left (⊥ : PrimeSpectrum ℂ) ∈ B k)
    (vuu : ∀ y, f y = 0 → g y ≠ 0 → f y + g y ≠ 0 → ∃ k, y.left (⊥ : PrimeSpectrum ℂ) ∈ B k)
    (uvu : ∀ y, f y ≠ 0 → g y = 0 → f y + g y ≠ 0 → ∃ k, y.left (⊥ : PrimeSpectrum ℂ) ∈ B k)
    (uuv : ∀ y, f y ≠ 0 → g y ≠ 0 → f y + g y = 0 → ∃ k, y.left (⊥ : PrimeSpectrum ℂ) ∈ C k)
    (vvv : ∀ y, f y = 0 → g y = 0 → ∃ k, y.left (⊥ : PrimeSpectrum ℂ) ∈ C k) :
    iSup (Sum.elim B C) = ⊤ := by
  apply top_unique
  apply atlasComplexLE D
  intro y _
  have left (h : ∃ k, y.left (⊥ : PrimeSpectrum ℂ) ∈ B k) :
      y.left (⊥ : PrimeSpectrum ℂ) ∈ iSup (Sum.elim B C) := by
    obtain ⟨k,hk⟩ := h
    exact (show B k ≤ iSup (Sum.elim B C) from le_iSup (Sum.elim B C) (.inl k)) hk
  have right (h : ∃ k, y.left (⊥ : PrimeSpectrum ℂ) ∈ C k) :
      y.left (⊥ : PrimeSpectrum ℂ) ∈ iSup (Sum.elim B C) := by
    obtain ⟨k,hk⟩ := h
    exact (show C k ≤ iSup (Sum.elim B C) from le_iSup (Sum.elim B C) (.inr k)) hk
  by_cases hf : f y = 0
  · by_cases hg : g y = 0
    · exact right (vvv y hf hg)
    · exact left (vuu y hf hg (by rw [hf,zero_add]; exact hg))
  by_cases hg : g y = 0
  · exact left (uvu y hf hg (by rw [hg,add_zero]; exact hf))
  by_cases h : f y + g y = 0
  · exact right (uuv y hf hg h)
  · exact left (uuu y hf hg h)

#print axioms fiveCover
end
end Q484.HeightFull.ActualVectorAtlas
