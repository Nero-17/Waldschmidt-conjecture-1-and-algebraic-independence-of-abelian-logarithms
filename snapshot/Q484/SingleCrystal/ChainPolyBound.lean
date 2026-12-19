import Q484.AddChange.Cost
import Mathlib.NumberTheory.Height.MvPolynomial

open Height Height.AdmissibleAbsValues Multiset MvPolynomial Q484.AddChange
namespace Q484.HeightFull
variable {K F I J : Type} [Field K] [Field F] [NumberField F] [Fintype J] [Nonempty J]

theorem chainPolyBound (p : J → MvPolynomial I F) (B : ℕ) (hB : 1 ≤ B)
    (hc : ∀ j, (p j).support.card ≤ B)
    {T : Type} [Fintype T] (a : T → F)
    (ha : ∀ j s, s ∈ (p j).support → ∃ t, a t = (p j).coeff s) :
    max (mulHeightBound p) 1 ≤ (B : ℝ) ^ totalWeight F *
      mulHeight (fun t : Option T => t.elim 1 a) := by
  classical
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
  refine max_le ?_ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) (one_le_mulHeight _))
  have hz : (fun t : Option T => t.elim 1 a) ≠ 0 :=
    fun h => one_ne_zero (α := F) (congrFun h none)
  have hcoeff (v : AbsoluteValue F ℝ) (j : J) (s) (hs : s ∈ (p j).support) :
      v ((p j).coeff s) ≤ size a v := by
    obtain ⟨t, ht⟩ := ha j s hs
    rw [← ht]
    exact le_size a v t
  rw [mulHeightBound_eq, mulHeight_eq hz, ← mul_assoc]
  gcongr
  · exact finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ => le_max_of_le_right zero_le_one
  · exact mul_nonneg (by positivity) (prod_map_nonneg fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
  · rw [← prod_replicate, totalWeight, ← map_const', ← prod_map_mul]
    refine prod_map_le_prod_map₀ _ _ (fun v _ ↦ Real.iSup_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun v _ ↦ ?_
    refine ciSup_le fun j => ?_
    change (∑ s ∈ (p j).support, v ((p j).coeff s)) ≤ (B : ℝ) * size a v
    refine (Finset.sum_le_sum (hcoeff v j)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc j) (zero_le_one.trans (one_le_size a v))
  · have hs : (fun v : nonarchAbsVal ↦
        ⨆ j, max (⨆ s : (p j).support, v.val ((p j).coeff s.val)) 1).HasFiniteMulSupport := by
      refine Function.HasFiniteMulSupport.iSup fun j ↦ ?_
      rcases isEmpty_or_nonempty (p j).support with hs₀ | hs₀
      · simp [Function.hasFiniteMulSupport_one]
      have H (s : (p j).support) : (p j).coeff s.val ≠ 0 := mem_support_iff.mp s.prop
      fun_prop (disch := simp [H])
    refine finprod_le_finprod₀ hs (fun v ↦ Real.iSup_nonneg fun _ => le_max_of_le_right zero_le_one)
      (by fun_prop) fun v => ciSup_le fun j => max_le ?_ (one_le_size a v.val)
    rcases isEmpty_or_nonempty (p j).support with h | h
    · rw [Real.iSup_of_isEmpty]
      exact zero_le_one.trans (one_le_size a v.val)
    exact ciSup_le fun s => hcoeff v.val j s.val s.property

#print axioms chainPolyBound
end Q484.HeightFull
