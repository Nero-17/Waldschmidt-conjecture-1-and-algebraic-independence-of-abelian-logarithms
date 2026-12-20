import Q484.FourierCut.MarkedCount
import Q484.FourierCut.TubeRows
namespace Q484.ChartPhysical
open Q484.FourierCut Q484.Tubes Filter Topology
set_option maxHeartbeats 2200000
theorem threeGridTubeN6 {ι : Type} [Fintype ι] {d : ℕ} (hd : 0 < d)
    (z : ι → (Fin d → ℂ) →ₗ[ℂ] ℂ) (v : Fin d → ℝ) (hv : ∀ i, z i (complexify v) ≠ 0)
    (h : (Fin d → ℂ) → ℂ)
    (hs : ∃ (x : Fin d → ℂ) (b : ι → (Fin d → ℂ) → ℂ), h = (fun y => ∏ j, b j y) ∧
      ∀ j, b j = (fun _ => 1) ∨ b j = (fun y => z j y - z j x)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N W : ℕ) (η : ℝ), 0 < N → 1 ≤ (W : ℝ) →
      C ≤ W → 8 * η ≤ ((W : ℝ) ^ c)⁻¹ → 1 / (N : ℝ) ≤ 8 * η →
      (siteTube N η {x | ‖h (complexify x)‖ < η}).card * W ^ 40 ≤ Fintype.card (Fin d → Fin N) := by
  classical
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨x,b,rfl,hb⟩ := hs
    let f := fun y => ‖∏ j, b j (complexify y)‖
    have hn : ∃ y, f y ≠ 0 := by
      obtain ⟨t,ht⟩ := (Set.finite_range (fun i => (z i x / z i (complexify v)).re)).exists_notMem
      refine ⟨t • v,norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr ?_)⟩
      intro i _
      rcases hb i with hi|hi
      · rw [hi]; exact one_ne_zero
      rw [hi]
      apply sub_ne_zero.mpr
      have eq : complexify (t • v) = (t : ℂ) • complexify v := by
        funext j
        change ((t * v j : ℝ) : ℂ) = (t : ℂ) * (v j : ℂ)
        rw [Complex.ofReal_mul]
      rw [eq,map_smul,smul_eq_mul]
      intro he
      apply ht
      exact ⟨i, by dsimp only; rw [← he,mul_div_cancel_right₀ _ (hv i),Complex.ofReal_re]⟩
    have ha (y : Fin (n+1) → ℂ) (s : Finset ι) :
        AnalyticAt ℂ (fun a => ∏ i ∈ s, b i a) y := by
      induction s using Finset.induction_on with
      | empty => simp; exact analyticAt_const
      | @insert i s hi ih =>
        simp only [Finset.prod_insert hi]
        have hbi : AnalyticAt ℂ (b i) y := by
          rcases hb i with e|e
          · rw [e]; exact analyticAt_const
          rw [e]
          exact ((z i).toContinuousLinearMap.analyticAt y).sub analyticAt_const
        exact hbi.mul ih
    obtain ⟨c,C,hc,hC,h⟩ := marked_count f hn (fun y =>
      ⟨fun _ => 1,fun a => ∏ i, b i a,contDiffAt_const,one_pos,ha _ _,
        Eventually.of_forall (fun _ => (one_mul _).symm)⟩) 41 (by norm_num)
    apply rows_siteTube_count f
    refine ⟨c,C,hc,hC,?_⟩
    intro N R eta hN hR he hm a ha H _ grid
    apply h N R eta hN hR he hm H grid
    intro j hj
    obtain ⟨y,r,_,hy,hf⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨y,hy,by simpa only [smul_zero,add_zero] using hf⟩
#print axioms threeGridTubeN6
end Q484.ChartPhysical

