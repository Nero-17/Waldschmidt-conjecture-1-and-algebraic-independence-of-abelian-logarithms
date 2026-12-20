import Q484.MixedSlots.ThreeGridClearN6
namespace Q484.ChartPhysical
open Q484.Crystal Filter
open scoped PeriodPair Topology
set_option maxHeartbeats 2200000
theorem threeGridProductPoleN6 {ι : Type} [Fintype ι] {d : ℕ} (pp : ι → PeriodPair)
    (z w : ι → (Fin d → ℂ) →ₗ[ℂ] ℂ) (x : Fin d → ℂ) :
    ∃ (h : (Fin d → ℂ) → ℂ) (g : (Fin d → ℂ) → ι × Fin 3 → ℂ),
      AnalyticAt ℂ h x ∧ (∀ j, AnalyticAt ℂ (fun y => g y j) x) ∧
      (∀ᶠ y in 𝓝 x, h y ≠ 0 → ∀ j, g y j = threeGridManyVectorN6 pp z w y j * h y ^ 3) ∧
      ∃ b : ι → (Fin d → ℂ) → ℂ, h = (fun y => ∏ i, b i y) ∧
        ∀ i, b i = (fun _ => 1) ∨ b i = (fun y => z i y - z i x) := by
  classical
  choose b a hb ha he hs using fun i => threeGridClearN6 pp z w i x
  have hp (s : Finset ι) : AnalyticAt ℂ (fun y => ∏ i ∈ s, b i y) x := by
    induction s using Finset.induction_on with
    | empty => simp; exact analyticAt_const
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hb i).mul ih
  refine ⟨fun y => ∏ i, b i y,fun y j => a j.1 y j.2 * (∏ i ∈ Finset.univ.erase j.1, b i y)^3,
    hp _,fun j => (ha j.1 j.2).mul ((hp _).pow 3),?_,b,rfl,hs⟩
  filter_upwards [eventually_all.mpr he] with y hy
  intro hn j
  have h := Finset.mul_prod_erase Finset.univ (fun i => b i y) (Finset.mem_univ j.1)
  rw [← h] at hn ⊢
  rw [hy j.1 (left_ne_zero_of_mul hn) j.2,mul_pow,mul_assoc]
#print axioms threeGridProductPoleN6
end Q484.ChartPhysical
