import Q484.HeightGrid.ArchMass
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Filter Matrix
open scoped Classical
variable {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
theorem chosenGridSum {B : Type} [Fintype B] (P : B → B → B → MvPolynomial (MarkParam I J) ℚ)
    (c : B → B → B → ℂ) (a : MarkIndex I J → ℤ) (D : ℕ) :
    ∃ b : ℕ, ∀ᶠ m : ℕ in atTop, ∀ L : ℕ, 1 ≤ L → L ≤ m^D →
    ∀ (x : MarkParam I J → Fin L) (i j : B),
    ‖∑ k, c i j k * aeval (fullPoint a (some x)) (P i j k)‖ ≤ (m:ℝ)^b := by
  let deg := (Finset.univ : Finset (B × B × B)).sup
    (fun p => (P p.1 p.2.1 p.2.2).totalDegree)
  let mass := fun p : B × B => ∑ k, ‖c p.1 p.2 k‖ * nodeMass (Algebra.ofId ℚ ℂ) 1 (P p.1 p.2 k)
  refine ⟨1+D*deg, ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop).eventually
    (eventually_ge_atTop (globalMass Finset.univ mass))] with m hm
  intro L hL hL' x i j
  have he : (Algebra.ofId ℚ ℂ).comp (aeval (fun i => gridNode ℚ (x i))) = aeval (fullPoint a (some x)) := by
    ext i
    simp [fullPoint, gridPoint, gridNode]
  rw [pow_add, pow_one, pow_mul]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul
    ((globalMass_le_max mass (Finset.mem_univ (i,j))).trans hm)
    (pow_le_pow_left₀ (by positivity) (show (L:ℝ) ≤ (m:ℝ)^D by exact_mod_cast hL') deg)
      (by positivity) (by positivity)))
  unfold mass
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, mul_assoc, ← he]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hd : (P i j k).totalDegree ≤ deg :=
    Finset.le_sup (f := fun p : B × B × B => (P p.1 p.2.1 p.2.2).totalDegree) (Finset.mem_univ (i,j,k))
  simpa only [AlgHom.comp_apply, aeval_eq_eval] using
    (nodeMass_bound (Algebra.ofId ℚ ℂ) L (P i j k) x).trans (nodeMass_scale _ L hL _ hd)
#print axioms chosenGridSum
end Q484.HeightGrid
