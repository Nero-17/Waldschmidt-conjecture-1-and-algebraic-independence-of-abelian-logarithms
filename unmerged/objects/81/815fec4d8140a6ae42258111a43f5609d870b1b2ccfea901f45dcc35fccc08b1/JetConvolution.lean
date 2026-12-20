import Q484.Smooth.JetAddition
import Q484.Local.ReceivingCorrection

namespace Q484.Mixed
open Q484.Local MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {d : ℕ} {F L V : Type} [Field F] [NormedField L] [IsUltrametricDist L]

def jetConvolution {R : Type} [CommSemiring R]
    (a b : (Fin d → ℕ) → R) (j : Fin d → ℕ) :=
  ∑ i ∈ Finset.Iic j, a (j-i) * b i

theorem jetConvolution_degree (P Q : (Fin d → ℕ) → MvPolynomial V F)
    {A B : ℕ} {j : Fin d → ℕ}
    (hp : ∀ i ≤ j, (P i).totalDegree ≤ A)
    (hq : ∀ i ≤ j, (Q i).totalDegree ≤ B) :
    (jetConvolution P Q j).totalDegree ≤ A+B := by
  unfold jetConvolution
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  exact (totalDegree_mul _ _).trans (Nat.add_le_add
    (hp (j-i) (fun t => Nat.sub_le (j t) (i t))) (hq i (Finset.mem_Iic.mp hi)))

theorem jetConvolution_close (σ : F →+* L) (φ : MvPolynomial V F →+* L)
    (a b : (Fin d → ℕ) → F) (P Q : (Fin d → ℕ) → MvPolynomial V F)
    {A B ε δ : ℝ} {j : Fin d → ℕ}
    (hp : ∀ i ≤ j, ‖σ (a i) - φ (P i)‖ ≤ ε ∧ ‖φ (P i)‖ ≤ A)
    (hq : ∀ i ≤ j, ‖σ (b i) - φ (Q i)‖ ≤ δ ∧ ‖σ (b i)‖ ≤ B) :
    ‖σ (jetConvolution a b j) - φ (jetConvolution P Q j)‖ ≤ max (ε*B) (A*δ) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hp j le_rfl).1
  have hB : 0 ≤ B := (norm_nonneg _).trans (hq j le_rfl).2
  simp only [jetConvolution, map_sum, map_mul, ← Finset.sum_sub_distrib]
  have aux (s : Finset (Fin d → ℕ)) (hs : s ⊆ Finset.Iic j) :
      ‖∑ i ∈ s, (σ (a (j-i)) * σ (b i) - φ (P (j-i)) * φ (Q i))‖ ≤ max (ε*B) (A*δ) := by
    induction s using Finset.induction_on with
    | empty => simpa using (mul_nonneg hε hB).trans (le_max_left (ε*B) (A*δ))
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_
        (ih (fun x hx => hs (Finset.mem_insert_of_mem hx))))
      have ha := hp (j-i) (fun t => Nat.sub_le (j t) (i t))
      have hb := hq i (Finset.mem_Iic.mp (hs (Finset.mem_insert_self _ _)))
      rw [show σ (a (j-i)) * σ (b i) - φ (P (j-i)) * φ (Q i) =
        (σ (a (j-i)) - φ (P (j-i))) * σ (b i) +
        φ (P (j-i)) * (σ (b i) - φ (Q i)) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul ha.1 hb.2 (norm_nonneg _) hε
      · rw [norm_mul]
        exact mul_le_mul ha.2 hb.1 (norm_nonneg _) ((norm_nonneg _).trans ha.2)
  exact aux _ (Finset.Subset.refl _)

#print axioms jetConvolution_close
end
end Q484.Mixed

