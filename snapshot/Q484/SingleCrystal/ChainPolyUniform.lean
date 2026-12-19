import Q484.SingleCrystal.ChainAffineSum
import Q484.SingleCrystal.ChainPolyBound
open Height MvPolynomial Q484.AddChange Module
namespace Q484.HeightFull
variable {K I J : Type} [Field K] [NumberField K] [Fintype J] [Nonempty J]

theorem chainPolyUniform (p : J → MvPolynomial I K) :
    ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      Real.log (max (mulHeightBound (fun j => MvPolynomial.map (algebraMap K F) (p j))) 1)
        ≤ C * finrank ℚ F := by
  classical
  let B := 1 + ∑ j, (p j).support.card
  let T := Σ j, ↥(p j).support
  let a : T → K := fun t => (p t.1).coeff t.2.val
  refine ⟨Real.log B + ∑ i, affineHeight (fun _ : Unit => a i), ?_⟩
  intro F _ _ _
  let b : T → F := fun i => algebraMap K F (a i)
  have hsub (j : J) : (MvPolynomial.map (algebraMap K F) (p j)).support ⊆ (p j).support := by
    intro s hs
    rw [MvPolynomial.mem_support_iff, coeff_map] at hs
    exact MvPolynomial.mem_support_iff.mpr fun h => hs (by rw [h, map_zero])
  have hB : 1 ≤ B := Nat.le_add_right .. 
  have h := chainPolyBound (fun j => MvPolynomial.map (algebraMap K F) (p j)) B hB
    (fun j => (Finset.card_le_card (hsub j)).trans
      ((Finset.single_le_sum (f := fun j => (p j).support.card) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)).trans (Nat.le_add_left ..))) b (by
          intro j s hs
          exact ⟨⟨j, s, hsub j hs⟩, by rw [coeff_map]⟩)
  have hh := Real.log_le_log (zero_lt_one.trans_le (le_max_right _ _)) h
  have hb : 0 < B := hB
  rw [Real.log_mul (by positivity) (zero_lt_one.trans_le (one_le_mulHeight _)).ne',
    Real.log_pow, NumberField.totalWeight_eq_finrank, ← logHeight_eq_log_mulHeight] at hh
  have hs := chainAffineSum b
  simp only [b, abscissaBaseChange] at hs
  unfold affineHeight at hs
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  rw [div_le_iff₀ hd] at hs
  exact hh.trans (by rw [add_mul, mul_comm (Real.log _)]; exact add_le_add le_rfl hs)

#print axioms chainPolyUniform
end Q484.HeightFull
