import Q484.HeightGrid.ArchMass
import Q484.HeightGrid.ArchNodes
import Q484.HeightFull.ChosenGridDirection
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Filter
open scoped Classical
variable {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
theorem chosenGridOrigin (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ)
    (a : MarkIndex I J → ℤ) (D : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {F : Type} [Field F] [CharZero F] (σ : F →ₐ[ℚ] ℂ) (L : ℕ),
    1 ≤ L → L ≤ m^D → ∀ (x : MarkParam I J → Fin L) (w : Word I J r),
    ‖σ (eval (fun i => gridNode F (x i)) (coefficients row col r f a F w))‖ ≤
      (m:ℝ)^(1+D*fixedDegree row col r f a) := by
  let P := fun w : Word I J r => markedJet row col (2*r)
    (fun j => (((Sum.elim a (0 : I → ℤ) j) : ℤ) : ℚ)) (rename Sum.inl f) w
  let mass := fun w => nodeMass (Algebra.ofId ℚ ℂ) 1 (P w)
  filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop).eventually
    (eventually_ge_atTop (globalMass Finset.univ mass))] with m hm
  intro F _ _ σ L hL hL' x w
  have he : σ.comp (aeval (fun i => gridNode F (x i))) =
      (Algebra.ofId ℚ ℂ).comp (aeval (fun i => gridNode ℚ (x i))) := by
    ext i
    simp [gridNode]
  have hv : σ (eval (fun i => gridNode F (x i)) (coefficients row col r f a F w)) =
      (Algebra.ofId ℚ ℂ) (eval (fun i => gridNode ℚ (x i)) (P w)) := by
    rw [coefficients, ← eval₂_eq_eval_map, ← aeval_def]
    simpa only [AlgHom.comp_apply, aeval_eq_eval] using DFunLike.congr_fun he (P w)
  have hd : (P w).totalDegree ≤ fixedDegree row col r f a :=
    Finset.le_sup (f := fun w => (P w).totalDegree) (Finset.mem_univ w)
  rw [hv, pow_add, pow_one, pow_mul]
  refine (nodeMass_bound _ L (P w) x).trans ((nodeMass_scale _ L hL _ hd).trans ?_)
  exact mul_le_mul ((globalMass_le_max mass (Finset.mem_univ w)).trans hm)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hL') _) (by positivity) (by positivity)
#print axioms chosenGridOrigin
end Q484.HeightGrid
