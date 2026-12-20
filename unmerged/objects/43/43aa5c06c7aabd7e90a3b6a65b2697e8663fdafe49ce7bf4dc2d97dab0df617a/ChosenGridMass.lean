import Q484.Readout.GridDenominator
import Q484.Stopping.JetMatrix
import Q484.HeightGrid.MassBounds
import Q484.Quant.Support
namespace Q484.HeightGrid
open Q484.Criterion Q484.Readout Q484.Stopping MvPolynomial
open scoped Classical
set_option maxHeartbeats 2500000
noncomputable section
variable {D : ℕ} {F V : Type} [Field F] [CharZero F] [Fintype V]
def gridWeightCoeff (j : Fin (D+1)) (n : ℕ) :=
  (lagrangeRow (Finset.univ.erase j) (gridNode ℂ) (gridNode ℂ j)).coeff n

theorem gridWeightCoeff_moment (i j : ℕ) (hi : i ≤ D) (hj : j ≤ D) :
    ∑ a : Fin (D+1), gridNode ℂ a ^ i * gridWeightCoeff a j = if i = j then 1 else 0 := by
  let x : Fin (D+1) → ℂ := gridNode ℂ
  have hx : Function.Injective x := fun a b h => Fin.ext (Nat.cast_injective (R:=ℂ) h)
  have hmat : jetBlock x * jetBlockInverse x = 1 := mul_eq_one_comm.mp (jetBlock_left_inverse x hx)
  have h := congrFun (congrFun hmat
    (⟨i,by omega⟩ : Fin (D+1))) (⟨j,by omega⟩ : Fin (D+1))
  simp only [Matrix.mul_apply,jetBlock,jetBlockInverse,Matrix.of_apply,Matrix.one_apply,
    Fin.mk.injEq] at h
  have hi' : (i.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hj' : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h' : (∑ a, gridNode ℂ a ^ i * gridWeightCoeff (D:=D) a j) *
      ((j.factorial:ℂ) / i.factorial) = if i = j then 1 else 0 := by
    rw [Finset.sum_mul, ← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold x gridWeightCoeff
    ring
  split_ifs at h' ⊢ with he
  · subst j
    simpa [hi'] using h'
  · exact (mul_eq_zero.mp h').resolve_right (div_ne_zero hj' hi')

theorem gridWeightCoeff_cartesian (m n : V →₀ ℕ) (hm : ∀ i, m i ≤ D) (hn : ∀ i, n i ≤ D) :
    ∑ a : V → Fin (D+1), (∏ i, gridNode ℂ (a i) ^ m i) *
      ∏ i, gridWeightCoeff (a i) (n i) = if m = n then 1 else 0 := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (a : Fin (D+1)) => gridNode ℂ a ^ m i * gridWeightCoeff a (n i))]
  have hrow (i : V) := gridWeightCoeff_moment _ _ (hm i) (hn i)
  simp_rw [hrow]
  split_ifs with h
  · subst n; simp
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp (show (⇑m) ≠ (⇑n) from fun he => h (DFunLike.coe_injective he))
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem gridMass_coeff (σ : F →ₐ[ℚ] ℂ) (p : MvPolynomial V F) (hd : p.totalDegree ≤ D)
    (n : V →₀ ℕ) (hn : n ∈ p.support) :
    σ (p.coeff n) = ∑ a : V → Fin (D+1), σ (eval (fun i => gridNode F (a i)) p) *
      ∏ i, gridWeightCoeff (a i) (n i) := by
  have he (m : V →₀ ℕ) (h : m ∈ p.support) (i : V) : m i ≤ D :=
    (monomial_le_degreeOf i h).trans ((degreeOf_le_totalDegree p i).trans hd)
  have hnode (a : Fin (D+1)) : σ (gridNode F a) = gridNode ℂ a := by simp [gridNode]
  simp only [MvPolynomial.eval_eq', map_sum, map_mul, map_prod, map_pow, hnode, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem n hn]
  · rw [← Finset.mul_sum, gridWeightCoeff_cartesian n n (he n hn) (he n hn), if_pos rfl, mul_one]
  · intro m hm hmn
    rw [← Finset.mul_sum, gridWeightCoeff_cartesian m n (he m hm) (he n hn), if_neg hmn, mul_zero]

def gridMassFactor (V : Type) [Fintype V] (D : ℕ) : ℝ :=
  ((D:ℝ)+1)^Fintype.card V * (((D:ℝ)+1)^Fintype.card V * ((1+(D:ℝ))^D)^Fintype.card V)

theorem gridMass_bound (σ : F →ₐ[ℚ] ℂ) (p : MvPolynomial V F) (hd : p.totalDegree ≤ D)
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ a : V → Fin (D+1), ‖σ (eval (fun i => gridNode F (a i)) p)‖ ≤ B) :
    nodeMass σ 1 p ≤ gridMassFactor V D * B := by
  have hc (n : V →₀ ℕ) (hn : n ∈ p.support) :
      ‖σ (p.coeff n)‖ ≤ ((D:ℝ)+1)^Fintype.card V * (B * ((1+(D:ℝ))^D)^Fintype.card V) := by
    rw [gridMass_coeff σ p hd n hn]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g:=fun _ => B * ((1+(D:ℝ))^D)^Fintype.card V) ?_).trans ?_
    · intro a _
      rw [norm_mul,norm_prod]
      refine mul_le_mul (hg a) ?_ (by positivity) hB
      simpa [gridWeightCoeff] using Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => norm_nonneg _)
        (fun i _ => gridLagrange_bound (a i) (n i))
    · simp [Fintype.card_fun]
  refine (nodeMass_le σ 1 le_rfl p hd hc).trans ?_
  have hs : (p.support.card:ℝ) ≤ ((D:ℝ)+1)^Fintype.card V := by
    exact_mod_cast Q484.Quant.supportCardBound p hd
  simp only [Nat.cast_one,one_pow,mul_one]
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  unfold gridMassFactor
  exact le_of_eq (by ring)

#print axioms gridMass_bound
end
end Q484.HeightGrid
