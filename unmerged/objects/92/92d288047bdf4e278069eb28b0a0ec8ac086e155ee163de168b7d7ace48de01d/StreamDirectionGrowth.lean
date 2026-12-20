import Q484.SingleCrystal.StreamDirectionGridSmall
namespace Q484.CompareFull
open Q484.JointCrystal Q484.CrystalFull Q484.HeightGrid Q484.Height MvPolynomial Filter
open scoped Classical
theorem streamDirectionGrowth {V : Type} (p : MvPolynomial V ℚ) (b : ℕ) :
    ∃ e : ℕ, ∀ᶠ m : ℕ in atTop, ∀ x : V → ℚ, (∀ j, ‖algebraMap ℚ ℂ (x j)‖ ≤ (m:ℝ)^b) →
      ‖algebraMap ℚ ℂ (eval x p)‖ ≤ (m:ℝ)^e := by
  have ht : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨1,?_⟩
    filter_upwards [ht.eventually (eventually_ge_atTop ‖algebraMap ℚ ℂ c‖)] with m hm
    intro x _
    rw [eval_C,pow_one]
    exact hm
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    refine ⟨max u v + 1,?_⟩
    filter_upwards [hu,hv,ht.eventually (eventually_ge_atTop 2)] with m h₁ h₂ hm
    intro x hx
    have h : 1 ≤ (m:ℝ) := le_trans (by norm_num : (1:ℝ) ≤ 2) hm
    rw [map_add,map_add,pow_succ]
    refine (norm_add_le _ _).trans ((add_le_add
      ((h₁ x hx).trans (pow_le_pow_right₀ h (le_max_left u v)))
      ((h₂ x hx).trans (pow_le_pow_right₀ h (le_max_right u v)))).trans ?_)
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  | mul_X p i hp =>
    obtain ⟨u,hu⟩ := hp
    refine ⟨u+b,?_⟩
    filter_upwards [hu] with m h
    intro x hx
    rw [map_mul,eval_X,map_mul,norm_mul,pow_add]
    exact mul_le_mul (h x hx) (hx i) (norm_nonneg _) (by positivity)

theorem streamDirectionGrowthAll {V W : Type} [Fintype W] (p : W → MvPolynomial V ℚ) (b : ℕ) :
    ∃ e : ℕ, ∀ᶠ m : ℕ in atTop, ∀ x : V → ℚ, (∀ j, ‖algebraMap ℚ ℂ (x j)‖ ≤ (m:ℝ)^b) →
      ∀ i, ‖algebraMap ℚ ℂ (eval x (p i))‖ ≤ (m:ℝ)^e := by
  choose u hu using fun i => streamDirectionGrowth (p i) b
  have ht : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨Finset.univ.sup u,?_⟩
  filter_upwards [Filter.eventually_all.mpr hu,ht.eventually (eventually_ge_atTop 1)] with m h hm
  intro x hx i
  exact (h i x hx).trans (pow_le_pow_right₀ (show 1 ≤ (m:ℝ) from hm)
    (Finset.le_sup (f:=u) (Finset.mem_univ i)))

#print axioms streamDirectionGrowthAll
end Q484.CompareFull
