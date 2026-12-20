import Q484.HeightFull.MarkedCompositeField
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Q484.Height
open NumberField hiding rootDiscr
open Q484.Geometry Q484.Readout Q484.Division Q484.Upper IntermediateField

variable {K Ω I : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  [IsAlgClosed Ω] [LinearOrder I] [Fintype I]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

set_option maxHeartbeats 2400000 in
theorem marked_cost_all_points

    (i : (PairIndex I → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω))
    (hi : Function.Injective i) (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (D : IntermediateField K Ω) [FiniteDimensional K D] (T : Finset ℕ) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ R, HasModelsOutside G B N R i p T →
      ∀ (F : IntermediateField K Ω) [FiniteDimensional K F] [Normal K F],
        IsColumnComposite G B N R D F →
        Module.finrank K F ≤ Module.finrank K (normalClosure K D Ω) * N ^ labelExponent I →
        letI : NumberField F := towerNumberField K F
        (Module.finrank ℚ F : ℝ) + rootDiscr F ≤ C * (N : ℝ) ^ (labelExponent I + 2) := by
  letI : NumberField (normalClosure K D Ω) := towerNumberField K _
  obtain ⟨S,hS,etale⟩ := exists_base_bad_set K
  obtain ⟨U,hU,unram⟩ := exists_relative_bad_set K (normalClosure K D Ω)
  let W := S ∪ U ∪ T.filter Nat.Prime
  have hW : ∀ l ∈ W, Nat.Prime l := by
    intro l hl
    rcases Finset.mem_union.mp hl with h|h
    · exact (Finset.mem_union.mp h).elim (hS l) (hU l)
    · exact (Finset.mem_filter.mp h).2
  refine ⟨divisionBoundConstant K W,?_⟩
  filter_upwards [eventually_ge_atTop (Module.finrank K (normalClosure K D Ω)),
    eventually_gt_atTop 0] with N lower pos
  have : NeZero N := ⟨pos.ne'⟩
  intro R models F fin normal shape degree
  apply composite_cost G B N R i p hi hex D F shape degree lower W hW
  · exact fun l hl hw => unram l hl (fun hu =>
      hw (Finset.mem_union_left _ (Finset.mem_union_right _ hu)))
  · intro l hl hw hd v hv hvp
    have hs : l ∉ S := fun h => hw (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have ht : l ∉ T := fun h => hw (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,hl⟩))
    have := etale l hl hs v
    exact good_fibre_of_models G B N R i p T models l hl ht hd v

set_option maxHeartbeats 2400000 in
theorem marked_hfield_all_points

    (i : (PairIndex I → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω))
    (hi : Function.Injective i) (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (D : IntermediateField K Ω) [FiniteDimensional K D] (T : Finset ℕ)
    :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 0 < k → ∀ R, HasModelsOutside G B (m^k) R i p T →
      ∀ (F : IntermediateField K Ω) [FiniteDimensional K F] [Normal K F],
        IsColumnComposite G B (m^k) R D F →
        Module.finrank K F ≤ Module.finrank K (normalClosure K D Ω) * (m^k) ^ labelExponent I →
        letI : NumberField F := towerNumberField K F
        (Module.finrank ℚ F : ℝ) + rootDiscr F ≤ (m:ℝ) ^ (k * (labelExponent I + 2) + 1) := by
  obtain ⟨C,hC⟩ := marked_cost_all_points G B i p hi hex D T
  obtain ⟨b,hb⟩ := eventually_atTop.1 hC
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop ⌈C⌉₊] with m hm hm'
  intro k hk R models F fin normal shape degree
  have h := hb (m^k) (hm.trans (Nat.le_self_pow hk.ne' m))
  have bound := h R models F shape degree
  have cm : C ≤ (m:ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast hm')
  rw [Nat.cast_pow, ← pow_mul] at bound
  rw [pow_succ', mul_comm (m:ℝ)]
  exact bound.trans (by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left cm (by positivity))

#print axioms marked_hfield_all_points
end Q484.Height


