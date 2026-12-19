import Q484.Rank.D11CommonSeparator
import Q484.Rank.D11Milne

namespace Q484.Rank
open Q484.Geometry
open scoped Classical CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ

/-- Apply rational separation on a fixed finite family of coordinate
functions to the geometric subgroup appearing in Milne descent. -/
theorem d11_separator_use23 (P : AbelianVariety ℚ)
    (H : AddSubgroup (P.pointsOver Ω))
    (hg : ∀ σ : Ω ≃ₐ[ℚ] Ω, ∀ y ∈ H, σ • y ∈ H)
    {I : Type*} [Fintype I] (coord : P.pointsOver Ω → I → Ω)
    (eqv : ∀ σ : Ω ≃ₐ[ℚ] Ω, ∀ x, coord (σ • x) = σ ∘ coord x)
    (z : P.pointsOver Ω) (a : I → Ω)
    (ann : ∀ x ∈ H, ∑ i, a i * coord x i = 0)
    (sep : ∑ i, a i * coord z i ≠ 0) :
    ∃ q : I → ℚ, (∀ x ∈ H, ∑ i, algebraMap ℚ Ω (q i) * coord x i = 0) ∧
      ∑ i, algebraMap ℚ Ω (q i) * coord z i ≠ 0 := by
  let S : H → Set (I → Ω) := fun x => {coord x.val}
  have stable : ∀ σ : Ω ≃ₐ[ℚ] Ω, ∀ j : H, ∀ x : I → Ω, x ∈ S j →
      ∃ k : H, σ ∘ x ∈ S k := by
    intro σ j x hx
    have ex : x = coord j.val := hx
    subst x
    exact ⟨⟨σ • j.val, hg σ j.val j.property⟩, (eqv σ j.val).symm⟩
  have van : ∀ j, ∀ x ∈ S j, ∑ i, a i * x i = 0 := by
    intro j x hx
    have ex : x = coord j.val := hx
    rw [ex]
    exact ann j.val j.property
  obtain ⟨q,hq,hz⟩ := d11_common_separator S stable (coord z) a van sep
  exact ⟨q, fun x hx => hq ⟨x,hx⟩ (coord x) rfl, hz⟩

#print axioms d11_separator_use23
end Q484.Rank
