import Q484.Geometry.Galois
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Height.SigmaExtension
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [AddCommGroup A]
    {U B H : Over (Spec (.of K))} [GrpObj B] [GrpObj H]
    (f : H ⟶ B) [IsMonHom f] (i : U ⟶ B) (s : U ⟶ H) (section_eq : s ≫ f = i)
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ A)
    (rC : schemePoints H (Over.mk (fieldSpecMap K L)) → ℂ)
    (norm : ∀ u : Over.mk (fieldSpecMap K L) ⟶ U, rC (Additive.ofMul (u ≫ s)) = 1)
    (bad : Set A)
    (cover : ∀ a ∉ bad, ∃ u : Over.mk (fieldSpecMap K L) ⟶ U,
      identify (Additive.ofMul (u ≫ i)) = a)

include section_eq norm cover in
theorem line_section_chart (σ : L ≃ₐ[K] L) (a : A) (ha : a ∉ bad) :
    ∃ z, identify (mapFieldPoints f z) = a ∧ rC z = 1 ∧ rC (σ • z) = 1 := by
  obtain ⟨u,hu⟩ := cover a ha
  refine ⟨Additive.ofMul (u ≫ s), ?_, norm u, ?_⟩
  · change identify (Additive.ofMul ((u ≫ s) ≫ f)) = a
    rw [Category.assoc, section_eq, hu]
  · change rC (Additive.ofMul (galoisArrow σ ≫ u ≫ s)) = 1
    rw [← Category.assoc]
    exact norm _

include section_eq norm cover in
theorem line_section_one (a : A) (ha : a ∉ bad) :
    ∃ z, identify (mapFieldPoints f z) = a ∧ rC z = 1 := by
  obtain ⟨z,hz,h,_⟩ := line_section_chart f i s section_eq identify rC norm bad cover 1 a ha
  exact ⟨z,hz,h⟩

include section_eq cover in
theorem line_scheme_section [Mono i] :
    ∃ t : A → schemePoints H (Over.mk (fieldSpecMap K L)),
      (∀ a ∉ bad, identify (mapFieldPoints f (t a)) = a) ∧
      (∀ (σ : L ≃ₐ[K] L) (a a' : A), a ∉ bad → a' ∉ bad →
        σ • identify.symm a = identify.symm a' → σ • t a = t a') ∧
      ∀ a ∉ bad, ∃ u : Over.mk (fieldSpecMap K L) ⟶ U, (t a).toMul = u ≫ s := by
  classical
  choose u hu using cover
  let t : A → schemePoints H (Over.mk (fieldSpecMap K L)) :=
    fun a => if ha : a ∉ bad then Additive.ofMul (u a ha ≫ s) else 0
  have ht (a : A) (ha : a ∉ bad) : (t a).toMul = u a ha ≫ s := by
    simp only [t, dif_pos ha]; rfl
  refine ⟨t, ?_, ?_, fun a ha => ⟨u a ha,ht a ha⟩⟩
  · intro a ha
    change identify (Additive.ofMul ((t a).toMul ≫ f)) = a
    rw [ht a ha,Category.assoc,section_eq,hu]
  · intro σ a a' ha ha' he
    have base (x : A) (h : x ∉ bad) : identify.symm x = Additive.ofMul (u x h ≫ i) :=
      (identify.symm_apply_eq.mpr (hu x h).symm)
    rw [base a ha,base a' ha'] at he
    have upper : galoisArrow σ ≫ u a ha = u a' ha' := by
      apply (cancel_mono i).mp
      rw [Category.assoc]
      exact congrArg Additive.toMul he
    apply Additive.toMul.injective
    change galoisArrow σ ≫ (t a).toMul = (t a').toMul
    rw [ht a ha,ht a' ha',← Category.assoc,upper]

end Q484.Height.SigmaExtension
