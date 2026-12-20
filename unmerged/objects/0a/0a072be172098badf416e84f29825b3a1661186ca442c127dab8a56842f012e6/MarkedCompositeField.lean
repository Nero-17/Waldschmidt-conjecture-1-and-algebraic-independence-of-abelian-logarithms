import Q484.HeightFull.UniformCost
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Q484.Height
open NumberField hiding rootDiscr
open Q484.Geometry Q484.Readout Q484.Division Q484.Upper IntermediateField

variable {K Ω I : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  [IsAlgClosed Ω] [LinearOrder I] [Fintype I]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

set_option maxHeartbeats 2400000 in
theorem marked_composite_hfield
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (PairIndex I → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω))
    (hi : Function.Injective i) (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (D : IntermediateField K Ω) [FiniteDimensional K D] (T : Finset ℕ)
    (models : ∀ᶠ N in atTop, HasModelsOutside G B N R i p T) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 0 < k →
      ∀ (F : IntermediateField K Ω) [FiniteDimensional K F] [Normal K F],
        IsColumnComposite G B (m^k) R D F →
        Module.finrank K F ≤ Module.finrank K (normalClosure K D Ω) * (m^k) ^ labelExponent I →
        letI : NumberField F := towerNumberField K F
        (Module.finrank ℚ F : ℝ) + rootDiscr F ≤ (m:ℝ) ^ (k * (labelExponent I + 2) + 1) := by
  obtain ⟨C,hC⟩ := uniform_composite_cost G B R i p hi hex D T
  obtain ⟨b,hb⟩ := eventually_atTop.1 (hC.and models)
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop ⌈C⌉₊] with m hm hm'
  intro k hk F fin normal shape degree
  have h := hb (m^k) (hm.trans (Nat.le_self_pow hk.ne' m))
  have bound := h.1 h.2 F shape degree
  have cm : C ≤ (m:ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast hm')
  rw [Nat.cast_pow, ← pow_mul] at bound
  rw [pow_succ', mul_comm (m:ℝ)]
  exact bound.trans (by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left cm (by positivity))

#print axioms marked_composite_hfield
end Q484.Height
