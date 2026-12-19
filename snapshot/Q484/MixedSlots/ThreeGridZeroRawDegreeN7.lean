import Q484.MixedSlots.ThreeGridZeroRawTransferN7
namespace Q484.MixedSlots
open Q484.Local Q484.Mixed Q484.Smooth Q484.Arch Q484.ChartPhysical MvPolynomial
open scoped Classical

theorem threeGridZeroRawDegreeN7 {K L Ω ι V : Type} [Field K] [NumberField K]
    [Field L] [Algebra L K] [Fintype ι] [Fintype V] {d : ℕ}
    (J : ℕ) (r₁ r₂ : ι → Fin d → MvPolynomial V L) (g₂ : ι → L)
    (q : Ω → MvPolynomial (V ⊕ (ι × Fin 3)) L) (D : ℕ)
    (deg : ∀ t a, (∑ i, a i) ≤ J → ∀ m,
      ((threeGridTaylor (threeGridManyFieldN6 r₁ r₂ g₂) (q t) a).coeff m).totalDegree ≤ D)
    (s : Ω × JetIndex d (J+1) × (V →₀ ℕ)) :
    (threeGridZeroRawF (K := K) J r₁ r₂ g₂ q s).totalDegree ≤ D := by
  unfold threeGridZeroRawF
  refine (totalDegree_rename_le _ _).trans ?_
  have h := deg s.1 s.2.1.val (Nat.le_of_lt_succ s.2.1.property) s.2.2
  simpa only [totalDegree, support_map_of_injective _ (algebraMap L K).injective] using h

#print axioms threeGridZeroRawDegreeN7
end Q484.MixedSlots
