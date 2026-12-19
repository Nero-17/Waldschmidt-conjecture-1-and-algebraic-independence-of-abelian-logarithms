import Q484.JointCrystal.CurveBoxCoefficients
namespace Q484.JointCrystal
open Q484.Main (sampledIndex stageSize stageSize_ge)
open Q484.General Q484.Scales Q484.Stopping Q484.Tensor Filter
theorem manyPairJetScale {ι : Type} [Fintype ι] [DecidableEq ι]
    {e : ι} {v : ι → ℂ} {G : Set (ι → ℤ)}
    {k p b d : ℕ} {j q : ℕ → ℕ} {pool : ℕ → Finset ℕ}
    (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, DenseSelectedAt e v G k p b d r (j r) (q r) (pool r))
    (E : ℕ) :
    ∀ᶠ r in atTop,
      let F := stageSystem v G d (level b d) (cutoff b) r (j r)
      let m := sampledIndex F (pool r) (q r)
      let D := Fintype.card ι
      d ≤ m ∧ (2*D*D + 2*D + 1)*(Scales.count b r (j r)+1) + (m*E+1) ≤ m^2 := by
  let C := 2*Fintype.card ι*Fintype.card ι + 2*Fintype.card ι + 1
  filter_upwards [hs,eventually_ge_atTop 1,(curveBoxScales hb hs).m_top.eventually
    (eventually_ge_atTop (d + 2*C + E + 1))] with r sel hr hm
  intro F m D
  change d + 2*C + E + 1 ≤ m at hm
  have hstep : step b (j r) ≤ cap b d :=
    (Nat.le_mul_of_pos_left _ (show 0 < 8*b by omega)).trans (cap_gt hb sel.stage.le).le
  have hl : Scales.count b r (j r) ≤ level b d r :=
    (Nat.pow_le_pow_right hr hstep).trans (Nat.lt_two_pow_self (n := r^cap b d)).le
  have hc : Scales.count b r (j r) ≤ m :=
    (hl.trans (stageSize_ge _ _ _ (one_le_pow₀ (by decide)))).trans sel.sampling.2.2.2.1
  refine ⟨by omega,?_⟩
  change C * _ + _ ≤ _
  have hm₁ : 1 ≤ m := by omega
  calc
    _ ≤ C*(m+m)+(m*E+m) := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
    _ = m*(2*C+E+1) := by ring
    _ ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
#print axioms manyPairJetScale
end Q484.JointCrystal
