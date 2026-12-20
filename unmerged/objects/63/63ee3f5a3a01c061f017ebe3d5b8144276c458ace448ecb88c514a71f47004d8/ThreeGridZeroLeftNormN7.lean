import Q484.MixedFull.ProductJet
import Q484.Division.IntegralNorm
namespace Q484.MixedSlots
open Q484.Mixed Q484.Smooth Q484.Arch Q484.Local NumberField
open scoped NumberField
set_option maxHeartbeats 1200000 in
theorem threeGridZeroLeftNormN7 {F G V R W : Type} [Field F] [NumberField F]
    [DecidableEq G] {d : ℕ} (J : ℕ)
    (values : R × W → G → (Fin d → ℕ) → F)
    (left : R → W → Matrix (JetIndex d J × G) (JetIndex d J × G) F)
    (hraw : ∀ r w, left r w = productJet J (values (r,w)))
    {E : V → Type} [∀ v, NormedField (E v)] [∀ v, IsUltrametricDist (E v)]
    (embed : ∀ v, F →+* E v) (den : V → 𝓞 F)
    (clear : ∀ v r w y (k : Fin d → ℕ), (∑ j, k j) ≤ J →
      IsIntegral ℤ (algebraMap (𝓞 F) F (den v) * values (r,w) y k))
    (H : ℝ)
    (price : ∀ v, 1 ≤ (2:ℝ)^H * ‖embed v (algebraMap (𝓞 F) F (den v))‖) :
    ∀ v r w i j, ‖embed v (left r w i j)‖ ≤ (2:ℝ)^H := by
  intro v r w i j
  have bound (y : G) (k : Fin d → ℕ) (hk : (∑ t, k t) ≤ J) :
      ‖embed v (values (r,w) y k)‖ ≤ (2:ℝ)^H := by
    have hi : ‖embed v (algebraMap (𝓞 F) F (den v) * values (r,w) y k)‖ ≤ 1 :=
      Q484.Division.integral_norm_le_one (embed v) (⟨_,clear v r w y k hk⟩ : 𝓞 F)
    have hp : 0 < ‖embed v (algebraMap (𝓞 F) F (den v))‖ := by
      by_contra! h
      have hz := le_antisymm h (norm_nonneg _)
      have bad := price v
      rw [hz,mul_zero] at bad
      exact not_le.mpr zero_lt_one bad
    rw [map_mul,norm_mul,mul_comm] at hi
    exact le_of_mul_le_mul_right (hi.trans (price v)) hp
  rw [hraw]
  simp only [productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk,
    Equiv.Perm.one_apply]
  by_cases h : i.2 = j.2 ∧ j.1.val ≤ i.1.val
  · simp only [h, ↓reduceIte]
    apply bound
    refine (Finset.sum_le_sum (fun t _ => Nat.sub_le (i.1.val t) (j.1.val t))).trans ?_
    exact (Nat.le_succ _).trans i.1.property
  · simp only [h, ↓reduceIte,map_zero,norm_zero]
    positivity

#print axioms threeGridZeroLeftNormN7
end Q484.MixedSlots
