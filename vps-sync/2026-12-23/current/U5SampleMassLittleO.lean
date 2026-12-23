import U5RealRetention
import U5TailLittleO
import Q484.Smooth.FinalBudget
import Q484.Scales.CoordinateGrid

namespace Q484.MovingCompare
open Q484.Scales Q484.Smooth Filter Asymptotics Real
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

noncomputable def u5SampleError (N s q H : ℕ) (x : ℝ) : ℝ :=
  ∑ d' : Fin H × (Fin q → Fin (N / 2^s)), ∑ y : Fin (q*s) → Bool,
    ∑ w : Fin (q*s) → Bool, |(∏ j, correctedHalf centeredLength
      (cosineDensity ⌊x^3/2⌋₊) (1/x) (w j) (samplePhase (N := N) d' y j)) -
        (if w = y then 1 else 0)|

private theorem u5MassBound (N s q H U : ℕ) (x : ℝ) (hx : 1024 ≤ x)
    (hc : 2^(q*s) * (H * (N / 2^s)^q) ≤ 2^(U/2))
    (hs : q*s+1 ≤ U) :
    ‖u5SampleError N s q H x‖ ≤ ‖(2:ℝ)^(2*U+1) * Real.exp (-x/2)‖ := by
  have nonneg : 0 ≤ u5SampleError N s q H x := by
    unfold u5SampleError
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [Real.norm_of_nonneg nonneg,Real.norm_of_nonneg (by positivity)]
  have card : 2^(q*s) * Fintype.card (Fin H × (Fin q → Fin (N / 2^s))) ≤ 2^U := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    exact hc.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self U 2))
  have bits : q*s ≤ 2^U := (Nat.le_of_succ_le hs).trans (Nat.lt_two_pow_self (n := U)).le
  obtain ⟨hn,he⟩ := cosine_tail_budget hx
  have hp : 0 < x := by linarith
  refine (sampleMass N s q H hn (show 0 ≤ 1/x by positivity)).trans ?_
  refine mul_le_mul ?_ he (by positivity) (by positivity)
  exact_mod_cast (show 2^(q*s+1) * Fintype.card (Fin H × (Fin q → Fin (N / 2^s))) *
      (q*s) ≤ 2^(2*U+1) from by
    rw [two_mul,pow_succ,pow_succ,pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right 2 (Nat.mul_le_mul card bits))
    exact le_of_eq (by ring))

private theorem u5RetainedCap (N s q H U : ℕ) (h : H*N^q ≤ 2^(U/2)) :
    2^(q*s) * (H * (N / 2^s)^q) ≤ 2^(U/2) := by
  have div : 2^s * (N / 2^s) ≤ N := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  rw [Nat.mul_comm q s,pow_mul,Nat.mul_left_comm,← mul_pow]
  exact (Nat.mul_le_mul_left H (Nat.pow_le_pow_left div q)).trans h

theorem u5_sample_mass_little_o {m D : ℕ → ℕ} (scale : PaperScale m D)
    {d k : ℕ} (hd : 0 < d) (hk : 2 ≤ k) :
    (∀ᶠ i in atTop,
      let N := (m i)^k
      let R := smoothR (m i)
      let s := gridS k (m i)
      let H := passiveSize (m i) d k
      let q := d^k * ⌈(X (m i))^3⌉₊^k
      let A := H * (N / 2^s)^q
      let loss := logb 2 ((H*N^q : ℕ) : ℝ) - ((q:ℝ)*s + logb 2 A)
      0 < A ∧ 0 ≤ loss ∧ loss ≤ 2*(q:ℝ)/(R^20 * log 2) ∧
        2^(q*s) * A ≤ 2^(auxU k (m i)/2)) ∧
    (fun i => u5SampleError ((m i)^k) (gridS k (m i)) (d^k * ⌈(X (m i))^3⌉₊^k)
      (passiveSize (m i) d k) (gridY (m i))) =o[atTop]
      (fun i => (2:ℝ)^(-((auxU k (m i):ℝ)^400))) := by
  have cap : ∀ᶠ i in atTop,
      let N := (m i)^k
      let s := gridS k (m i)
      let H := passiveSize (m i) d k
      let q := d^k * ⌈(X (m i))^3⌉₊^k
      2^(q*s) * (H * (N / 2^s)^q) ≤ 2^(auxU k (m i)/2) := by
    filter_upwards [eventual_paper_registers scale hd hk (show (0:ℝ) < 1 by norm_num)]
      with i regs
    intro N s H q
    exact u5RetainedCap N s q H _ regs.2.2.2.2.1
  constructor
  · filter_upwards [u5_real_retention scale hd hk,cap] with i retain hc
    exact ⟨retain.1,retain.2.1,retain.2.2,hc⟩
  have grow : Tendsto (fun i => gridY (m i)) atTop atTop :=
    (tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).comp (smooth_top.comp scale.m_top)
  refine IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [cap,grow.eventually (eventually_ge_atTop 1024),
    scale.coordinate_grid (show 0 < k by omega) (pow_pos hd k),
    (scale.u5_tail_little_o hk).def hε] with i hc hx grid tail
  exact (u5MassBound ((m i)^k) (gridS k (m i)) (d^k * ⌈(X (m i))^3⌉₊^k)
    (passiveSize (m i) d k) (auxU k (m i)) (gridY (m i)) hx hc grid.2.2.2.2.2.1).trans tail

#print axioms u5SampleError
#print axioms u5_sample_mass_little_o
end Q484.MovingCompare
