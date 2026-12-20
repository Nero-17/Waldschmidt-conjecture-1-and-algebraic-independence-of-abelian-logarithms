import Q484.Curve.ExactEvaluation

namespace Q484.Curve

theorem graph_section_of_inverse {B W C : Type*}
    [AddCommGroup B] [Module ℚ B] [AddCommGroup W] [Module ℚ W]
    [AddCommGroup C] [Module ℚ C]
    (D : Submodule ℚ (B →ₗ[ℚ] W))
    (π : C →ₗ[ℚ] B) (r : C →ₗ[ℚ] W) (inv : B →ₗ[ℚ] C)
    (a : ℚ) (ha : a ≠ 0)
    (right : ∀ b, π (inv b) = a • b)
    (left : ∀ c, inv (π c) = a • c)
    (algebraic : r.comp inv ∈ D) :
    (∀ w, ((0 : B), w) ∈ LinearMap.range (π.prod r) → w = 0) ∧
    ∃ f : D, ∀ b, (b, f.val b) ∈ LinearMap.range (π.prod r) := by
  constructor
  · rintro w ⟨c, hc⟩
    change (π c, r c) = (0, w) at hc
    obtain ⟨hp, hr⟩ := Prod.mk.inj hc
    have h := left c
    rw [hp, map_zero] at h
    have hz := (smul_eq_zero.mp h.symm).resolve_left ha
    rw [← hr, hz, map_zero]
  · refine ⟨⟨a⁻¹ • r.comp inv, D.smul_mem _ algebraic⟩, ?_⟩
    intro b
    refine ⟨a⁻¹ • inv b, ?_⟩
    change (π (a⁻¹ • inv b), r (a⁻¹ • inv b)) = (b, a⁻¹ • r (inv b))
    rw [map_smul, right, inv_smul_smul₀ ha, map_smul]

theorem log_mem_of_local_closure {X V : Type*} [TopologicalSpace X]
    [TopologicalSpace V] {S : Set X} {T : Set V} {L : X → V}
    (hL : Continuous L) (hT : IsClosed T) (h : Set.MapsTo L S T)
    {x : X} (hx : x ∈ closure S) : L x ∈ T :=
  closure_minimal (show S ⊆ L ⁻¹' T from h) (hT.preimage hL) hx

end Q484.Curve
