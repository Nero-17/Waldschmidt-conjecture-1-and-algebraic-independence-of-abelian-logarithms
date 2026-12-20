import Q484.AddBounds.Finite
import Q484.HeightFull.MarkedUnit

namespace Q484.Height.MarkedUnit
open NumberField Filter Q484.AddBounds MvPolynomial Real

variable {K L I J : Type*} [Field K] [NumberField K] [NormedField L]
    [IsUltrametricDist L] [Algebra K L] [Fintype J] [Nonempty J]

omit [IsUltrametricDist L] in
theorem normalize_max [Fintype I] [Nonempty I] (x : I → L) (hx : ∃ i, x i ≠ 0) :
    ∃ i, x i ≠ 0 ∧ ∀ j, ‖x j / x i‖ ≤ 1 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖x j‖) Finset.univ_nonempty
  obtain ⟨k,hk⟩ := hx
  have hp := (norm_pos_iff.mpr hk).trans_le (hi k (Finset.mem_univ _))
  refine ⟨i,norm_pos_iff.mp hp,fun j => ?_⟩
  rw [norm_div,div_le_iff₀ hp,one_mul]
  exact hi j (Finset.mem_univ _)

theorem principal_max (v : FinitePlace K) (extending : ∀ z : K, ‖algebraMap K L z‖ = v z)
    (f g : J → MvPolynomial I K) (x : I → L) (hx : ∀ i, ‖x i‖ ≤ 1)
    (bez : ∑ j, aeval x (g j) * aeval x (f j) = 1) :
    ∃ j, aeval x (f j) ≠ 0 ∧ ‖(aeval x (f j))⁻¹‖ ≤ finiteEvalBound g v ∧
      ∀ k, ‖aeval x (f k)‖ ≤ ‖aeval x (f j)‖ := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun k => ‖aeval x (f k)‖) Finset.univ_nonempty
  have bg := zero_le_one.trans (finiteEvalBound_spec g v).1
  have h : 1 ≤ finiteEvalBound g v * ‖aeval x (f j)‖ := by
    rw [← norm_one (α := L), ← bez]
    apply Q484.Local.receiving_sum IsUltrametricDist.norm_add_le_max _ (mul_nonneg bg (norm_nonneg _))
    intro k
    rw [norm_mul]
    exact mul_le_mul (finite_eval_le g v L extending k x hx)
      (hj k (Finset.mem_univ _)) (norm_nonneg _) bg
  have hn : aeval x (f j) ≠ 0 := by
    intro e
    rw [e,norm_zero,mul_zero] at h
    exact one_ne_zero (le_antisymm h zero_le_one)
  refine ⟨j,hn,?_,fun k => hj k (Finset.mem_univ _)⟩
  rw [norm_inv, ← one_div,div_le_iff₀ (norm_pos_iff.mpr hn)]
  exact h

variable {A : Type*} [Finite A]

noncomputable def graphCost (g : J → MvPolynomial I K) (p : A → MvPolynomial (Fin 3 × I) K)
    (d : ℕ) (v : FinitePlace K) :=
  log (finiteEvalBound p v * (finiteEvalBound g v ^ 3) ^ d)

theorem graphCost_cofinite (g : J → MvPolynomial I K) (p : A → MvPolynomial (Fin 3 × I) K)
    (d : ℕ) : ∀ᶠ v in cofinite, graphCost g p d v = 0 := by
  filter_upwards [almost_finiteEvalBound g, almost_finiteEvalBound p] with v hg hp
  simp [graphCost,hg,hp]

theorem graph_bound (v : FinitePlace K) (extending : ∀ z : K, ‖algebraMap K L z‖ = v z)
    (g : J → MvPolynomial I K) (p : A → MvPolynomial (Fin 3 × I) K)
    (d : ℕ) (x : Fin 3 × I → L) (hx : ∀ i, ‖x i‖ ≤ 1)
    (D : Fin 3 → L) (hD : ∀ i, ‖(D i)⁻¹‖ ≤ finiteEvalBound g v)
    (u : Lˣ) (rep : ∀ z : L, z = ↑u ∨ z = ↑u⁻¹ →
      ∃ a, z = aeval x (p a) * (∏ i, (D i)⁻¹) ^ d) :
    ‖(u : L)‖ ≤ exp (graphCost g p d v) ∧ ‖(↑u⁻¹ : L)‖ ≤ exp (graphCost g p d v) := by
  have hg := zero_lt_one.trans_le (finiteEvalBound_spec g v).1
  have hp := zero_lt_one.trans_le (finiteEvalBound_spec p v).1
  have hprod : ‖∏ i, (D i)⁻¹‖ ≤ finiteEvalBound g v ^ 3 := by
    rw [norm_prod]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => norm_nonneg ((D i)⁻¹)) (fun i _ => hD i)
  have h (z : L) (hz : z = ↑u ∨ z = ↑u⁻¹) : ‖z‖ ≤ exp (graphCost g p d v) := by
    obtain ⟨a,ha⟩ := rep z hz
    rw [ha,norm_mul,norm_pow,graphCost,Real.exp_log (by positivity)]
    exact mul_le_mul (finite_eval_le p v L extending a x hx)
      (pow_le_pow_left₀ (norm_nonneg _) hprod d) (by positivity) hp.le
  exact ⟨h _ (.inl rfl), h _ (.inr rfl)⟩

theorem graph_selected {G : Type*} [AddCommGroup G]
    (v : FinitePlace K) (extending : ∀ z : K, ‖algebraMap K L z‖ = v z)
    (f g : J → MvPolynomial I K) (p : A → MvPolynomial (Fin 3 × I) K)
    (d : ℕ) (x : G → I → L) (hx : ∀ y i, ‖x y i‖ ≤ 1)
    (bez : ∀ y, ∑ j, aeval (x y) (g j) * aeval (x y) (f j) = 1)
    (u : J → J → J → G → G → Lˣ)
    (rep : ∀ y z (j : Fin 3 → J), let w : Fin 3 → G := ![y,z,y+z]
      let e := u (j 0) (j 1) (j 2) y z
      (∀ i, aeval (x (w i)) (f (j i)) ≠ 0) →
      ∀ b : L, b = ↑e ∨ b = ↑e⁻¹ → ∃ a,
        b = aeval (fun i : Fin 3 × I => x (w i.1) i.2) (p a) *
          (∏ i, (aeval (x (w i)) (f (j i)))⁻¹) ^ d) :
    ∃ chart : G → J, (∀ y, aeval (x y) (f (chart y)) ≠ 0) ∧
      ∀ y z, let e := u (chart y) (chart z) (chart (y+z)) y z
             ‖(e : L)‖ ≤ exp (graphCost g p d v) ∧ ‖(↑e⁻¹ : L)‖ ≤ exp (graphCost g p d v) := by
  choose chart hne hbound hmax using fun y => principal_max v extending f g (x y) (hx y) (bez y)
  refine ⟨chart,hne,?_⟩
  intro y z
  let w : Fin 3 → G := ![y,z,y+z]
  exact graph_bound v extending g p d (fun i => x (w i.1) i.2) (fun i => hx _ _)
    (fun i => aeval (x (w i)) (f (chart (w i)))) (fun i => hbound (w i))
    (u (chart y) (chart z) (chart (y+z)) y z)
    (rep y z (fun i => chart (w i)) (fun i => hne (w i)))

end Q484.Height.MarkedUnit

