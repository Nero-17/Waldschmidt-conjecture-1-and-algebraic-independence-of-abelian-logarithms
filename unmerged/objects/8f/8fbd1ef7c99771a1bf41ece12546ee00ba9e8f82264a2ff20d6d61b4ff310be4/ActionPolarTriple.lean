import Q484.HeightFull.ActionThreeOpens
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Height
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra K ℂ] (C : AbelianVariety K)
local notation "E" => C.pointsOver ℂ
local notation "H" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))

noncomputable def actionPolarAway (x : H) : C.variety.left.Opens := by
  have hx : x.toMul.left ≫ C.variety.hom = 𝟙 (Spec (CommRingCat.of K)) := Over.w x.toMul
  have : IsClosedImmersion (x.toMul.left ≫ C.variety.hom) := by rw [hx]; change IsClosedImmersion (𝟙 (Spec (CommRingCat.of K))); infer_instance
  have : IsClosedImmersion x.toMul.left := IsClosedImmersion.of_comp x.toMul.left C.variety.hom
  exact ⟨_,(Scheme.Hom.isClosedEmbedding x.toMul.left).isClosed_range.isOpen_compl⟩

noncomputable def actionPolarU (x : H) : C.variety.left.Opens :=
  actionPolarAway C 0 ⊓ actionPolarAway C (-x)

noncomputable def actionPolarV (x : H) (P : C.variety.left.Opens) : C.variety.left.Opens :=
  P ⊓ actionPolarAway C (-x)

noncomputable def actionPolarW (x : H) (P : C.variety.left.Opens) : C.variety.left.Opens :=
  ((pointTranslation x).left ⁻¹ᵁ P) ⊓ actionPolarAway C 0

theorem actionPolarAwayMem (x : H) (y : E) :
    y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarAway C x ↔
      y ≠ restrictPoints C.variety (fieldPointArrow K ℂ) x := by
  have hx : x.toMul.left ≫ C.variety.hom = 𝟙 (Spec (CommRingCat.of K)) := Over.w x.toMul
  change y.toMul.left (⊥ : PrimeSpectrum ℂ) ∉ Set.range x.toMul.left ↔ _
  apply not_congr
  constructor
  · rintro ⟨t,ht⟩
    let g : Spec (.of ℂ) ⟶ C.variety.left := y.toMul.left
    let f : Spec (.of K) ⟶ C.variety.left := x.toMul.left
    obtain ⟨p,_,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := f) _ _ ht.symm
    have : IsDominant (pullback.fst g f) := by
      constructor
      intro z
      exact subset_closure ⟨p, @Subsingleton.elim (PrimeSpectrum ℂ) _ _ _⟩
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change g = fieldSpecMap K ℂ ≫ f
    have hg : g ≫ C.variety.hom = fieldSpecMap K ℂ := Over.w y.toMul
    have hf : f ≫ C.variety.hom = 𝟙 _ := hx
    apply ext_of_isDominant_of_isSeparated C.variety.hom
      (by rw [hg,Category.assoc,hf,Category.comp_id]) (pullback.fst g f)
    have eq := pullback.condition (f := g) (g := f)
    have hh := congrArg (fun a => a ≫ C.variety.hom) eq
    rw [Category.assoc, Category.assoc, hf, hg, Category.comp_id] at hh
    rw [← Category.assoc,hh]
    exact eq
  · rintro rfl
    exact ⟨fieldSpecMap K ℂ (⊥ : PrimeSpectrum ℂ),rfl⟩

theorem actionPolarAwayMiss (x : H) (y : C.variety.left) (hy : y ∉ actionPolarAway C x) :
    y = (restrictPoints C.variety (fieldPointArrow K ℂ) x).toMul.left (⊥ : PrimeSpectrum ℂ) := by
  change ¬ (y ∉ Set.range x.toMul.left) at hy
  obtain ⟨z,rfl⟩ := not_not.mp hy
  rw [show z = fieldSpecMap K ℂ (⊥ : PrimeSpectrum ℂ) from @Subsingleton.elim (PrimeSpectrum K) _ _ _]
  rfl

theorem actionPolarTriple (x : H) (q : E)
    (hq : restrictPoints C.variety (fieldPointArrow K ℂ) x = q) (hn : q ≠ 0)
    (P : C.variety.left.Opens) (hP : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ P) :
      (∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarU C x ↔ a ≠ 0 ∧ a+q ≠ 0) ∧
      (∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarV C x P ↔
        a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ P ∧ a+q ≠ 0) ∧
      (∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarW C x P ↔
        (a+q).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ P ∧ a ≠ 0) ∧
      (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarV C x P ∧
      (-q).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarW C x P ∧
      (∃ o : Over.mk (𝟙 (Spec (.of K))) ⟶ vectorOpen C (actionPolarV C x P), o ≫ vectorOpenMap C (actionPolarV C x P) = 1) ∧
      ∀ y : C.variety.left, y ∈ actionPolarU C x ∨ y ∈ actionPolarV C x P ∨ y ∈ actionPolarW C x P := by
  have hA := actionPolarAwayMem C 0
  have hB := actionPolarAwayMem C (-x)
  simp only [map_zero] at hA
  simp only [map_neg,hq,ne_eq,← add_eq_zero_iff_eq_neg] at hB
  have ht (a : E) : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ (pointTranslation x).left ⁻¹ᵁ P ↔
      (a+q).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ P := by
    change (a.toMul ≫ pointTranslation x).left (⊥ : PrimeSpectrum ℂ) ∈ P ↔ _
    rw [actionTranslationComplex C x a,hq]
  have hv : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarV C x P :=
    ⟨hP,(hB 0).mpr (by simpa using hn)⟩
  have hw : (-q).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarW C x P :=
    ⟨(ht _).mpr (by rw [neg_add_cancel]; exact hP),(hA _).mpr (neg_ne_zero.mpr hn)⟩
  refine ⟨fun a => and_congr (hA a) (hB a),fun a => and_congr Iff.rfl (hB a),
    fun a => and_congr (ht a) (hA a), hv, hw,(actionOriginLift C _).mp hv,?_⟩
  intro y
  by_cases ha : y ∈ actionPolarAway C 0
  · by_cases hb : y ∈ actionPolarAway C (-x)
    · exact Or.inl ⟨ha,hb⟩
    · rw [actionPolarAwayMiss C (-x) y hb,map_neg,hq]
      exact Or.inr (Or.inr hw)
  · rw [actionPolarAwayMiss C 0 y ha,map_zero]
    exact Or.inr (Or.inl hv)

#print axioms actionPolarAwayMem
#print axioms actionPolarAwayMiss
#print axioms actionPolarTriple
end Q484.HeightFull
