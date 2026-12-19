import Mathlib

namespace Q484.MixedSlots

theorem threeShiftComplexGapN7 (Λ : AddSubgroup ℂ) [DiscreteTopology Λ] :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ Λ, ‖x‖ < d → x = (0 : ℂ) := by
  obtain ⟨d,hd,h⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({0} : Set Λ))
    (0 : Λ) (Set.mem_singleton _)
  refine ⟨d,hd,fun x hx hnorm => ?_⟩
  have eq : (⟨x,hx⟩ : Λ) = 0 := by
    apply Set.mem_singleton_iff.mp
    apply h
    rw [Metric.mem_ball]
    change dist x (0 : ℂ) < d
    rwa [dist_zero_right]
  exact congrArg (fun z : Λ => (z : ℂ)) eq

theorem threeShiftComplexSepN7 {E : Type*} [AddCommGroup E] (q : ℂ →+ E)
    {d : ℝ} (hd : 0 < d) (gap : ∀ x ∈ q.ker, ‖x‖ < d → x = (0 : ℂ))
    {N : ℕ} (hN : 0 < N) {a y z : E}
    (hy : ∃ u : ℂ, q u = y-a ∧ ‖u‖ ≤ d/(3*N))
    (hz : ∃ v : ℂ, q v = z-a ∧ ‖v‖ ≤ d/(3*N))
    (kill : N • (y-z) = 0) : y = z := by
  obtain ⟨u,hu,bu⟩ := hy
  obtain ⟨v,hv,bv⟩ := hz
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : N • (u-v) ∈ q.ker := by
    rw [AddMonoidHom.mem_ker,map_nsmul,map_sub,hu,hv,sub_sub_sub_cancel_right,kill]
  have small : ‖N • (u-v)‖ < d := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg hn.le]
    have hb := mul_le_mul_of_nonneg_left (norm_sub_le u v) hn.le
    have hp : 0 < 3 * (N : ℝ) := by positivity
    have hu' := (le_div_iff₀ hp).mp bu
    have hv' := (le_div_iff₀ hp).mp bv
    nlinarith
  have eq := gap _ hm small
  rw [nsmul_eq_mul] at eq
  have e := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by exact_mod_cast hN.ne'))
  simpa using congrArg (fun b => b + a) (hu.symm.trans ((congrArg q e).trans hv))

theorem threeShiftComplexRowsN7 {G B V L : Type} [AddCommGroup G]
    {E : B → Type} [∀ b, AddCommGroup (E b)]
    (π : ∀ b, G →+ E b) (proj : L → B)
    (q : ∀ v : V, ∀ l : L, ℂ →+ E (proj l))
    (disc : ∀ v l, DiscreteTopology (q v l).ker) :
    ∃ d : V → L → ℝ, (∀ v l, 0 < d v l) ∧
      ∀ (N : ℕ), 0 < N → ∀ (a : ∀ _ : V, ∀ l, E (proj l)) (hit : V → L → G → Prop),
      (∀ v l y, hit v l y → ∃ u : ℂ, q v l u = π (proj l) y - a v l ∧ ‖u‖ ≤ d v l/(3*N)) →
      ∀ v l y z, hit v l y → hit v l z →
        N • (π (proj l) y - π (proj l) z) = 0 → π (proj l) y = π (proj l) z := by
  choose d hd gap using fun v l => @threeShiftComplexGapN7 (q v l).ker (disc v l)
  exact ⟨d,hd,fun _ hn _ _ h v l y z hy hz =>
    threeShiftComplexSepN7 (q v l) (hd v l) (gap v l) hn (h v l y hy) (h v l z hz)⟩

#print axioms threeShiftComplexGapN7
#print axioms threeShiftComplexSepN7
#print axioms threeShiftComplexRowsN7
end Q484.MixedSlots
