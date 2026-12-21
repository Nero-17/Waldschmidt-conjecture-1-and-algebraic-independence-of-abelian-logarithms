import Q484.Rank.D11ChartCoords23

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped Classical CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ

theorem d11_chart_separator23 (P : AbelianVariety ℚ) (R : CommRingCat.{0})
    (u : Spec R ⟶ P.variety.left) [Mono u] {I : Type*} [Fintype I] (r : I → R)
    (H : AddSubgroup (P.pointsOver Ω))
    (hg : ∀ σ : Ω ≃ₐ[ℚ] Ω, ∀ y ∈ H, σ • y ∈ H)
    (z : P.pointsOver Ω) (t : R ⟶ CommRingCat.of Ω)
    (ht : Spec.map t ≫ u = z.toMul.left) (a : I → Ω)
    (ann : ∀ x ∈ H, ∀ f : R ⟶ CommRingCat.of Ω,
      Spec.map f ≫ u = x.toMul.left → ∑ i, a i * f (r i) = 0)
    (sep : ∑ i, a i * t (r i) ≠ 0) :
    ∃ q : I → ℚ, (∀ x ∈ H, ∀ f : R ⟶ CommRingCat.of Ω,
      Spec.map f ≫ u = x.toMul.left →
      ∑ i, algebraMap ℚ Ω (q i) * f (r i) = 0) ∧
      ∑ i, algebraMap ℚ Ω (q i) * t (r i) ≠ 0 := by
  obtain ⟨c,hc,he⟩ := d11_chart_coords23 P R u r
  let D (x : P.pointsOver Ω) := ∃ f : R ⟶ CommRingCat.of Ω,
    Spec.map f ≫ u = x.toMul.left
  have stable (σ : Ω ≃ₐ[ℚ] Ω) (x : P.pointsOver Ω) (h : D x) : D (σ • x) := by
    obtain ⟨f,hf⟩ := h
    refine ⟨f ≫ CommRingCat.ofHom σ.toRingEquiv.toRingHom, ?_⟩
    rw [Spec.map_comp, Category.assoc, hf]
    rfl
  let b (x : P.pointsOver Ω) := if D x then c x else 0
  have hb (σ : Ω ≃ₐ[ℚ] Ω) (x : P.pointsOver Ω) : b (σ • x) = σ ∘ b x := by
    by_cases h : D x
    · simp only [b, if_pos h, if_pos (stable σ x h), he]
    · have hn : ¬ D (σ • x) := fun hh => h (by
        simpa only [inv_smul_smul] using stable σ⁻¹ _ hh)
      funext i
      simp only [b, if_neg h, if_neg hn, Function.comp_apply, Pi.zero_apply, map_zero]
  have readB (x : P.pointsOver Ω) (f : R ⟶ CommRingCat.of Ω)
      (hf : Spec.map f ≫ u = x.toMul.left) (i : I) : b x i = f (r i) := by
    have h : D x := ⟨f,hf⟩
    simp only [b, if_pos h, hc x f hf]
  have ha (x : P.pointsOver Ω) (hx : x ∈ H) : ∑ i, a i * b x i = 0 := by
    by_cases h : D x
    · obtain ⟨f,hf⟩ := h
      simpa only [readB x f hf] using ann x hx f hf
    · simp [b,h]
  have hz : ∑ i, a i * b z i ≠ 0 := by simpa only [readB z t ht] using sep
  obtain ⟨q,hq,hzq⟩ := d11_separator_use23 P H hg b hb z a ha hz
  refine ⟨q, ?_, ?_⟩
  · intro x hx f hf
    simpa only [readB x f hf] using hq x hx
  · simpa only [readB z t ht] using hzq

#print axioms d11_chart_separator23
end Q484.Rank
