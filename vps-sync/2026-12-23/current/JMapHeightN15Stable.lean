import Q484.Quant.Stability
namespace Q484.Quant
open Q484.Main Q484.Readout Q484.Stopping Filter Finset
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1400000 in
theorem n15Stable (k : ℕ) (F : ℕ → Set (TensorWord ι k → ℤ))
    (y : ℕ → ℝ) (bits : ℕ → ℕ) (hy : Tendsto y atTop atTop)
    (hbits : Tendsto (fun i => (bits i : ℝ) * Real.log (y i) / y i) atTop (𝓝 0))
    (hrows : ∀ᶠ i in atTop, ∀ f ∈ F i, ∀ l, (f l).natAbs ≤ 2 ^ bits i)
    {β L a ε w u : ℝ} (hk : 1 ≤ k) (hw : 1 ≤ w) (hu : w ≤ u) (ha : 0 < a) (he : 0 < ε)
    (lower : 1 / ((2*(k : ℝ)+ε)*u) < β) (upper : β < 1 / (2*(k : ℝ)*w))
    (hlower : 2*a*(k : ℝ)*w < L) (hupper : L < a / β) (V : ℝ)
    {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)] :
    let P := fun i => primeWindowSet ⌊y i⌋₊
    let W := fun i (l : ↥(P i)) => reducedEquationLattice l.val (F i)
    ∀ (B : ∀ i, ∀ l : ↥(P i), Submodule (ZMod l.val) (TensorWord ι k → ZMod l.val))
      [∀ i, ∀ l : ↥(P i), Fintype (B i l →ₗ[ZMod l.val] W i l)]
      (h : ∀ i, ∀ l : ↥(P i), IsCompl (W i l) (B i l))
      (ρ : ∀ i, ∀ l : ↥(P i), G i →* ((TensorWord ι k → ZMod l.val) ≃ₗ[ZMod l.val]
        (TensorWord ι k → ZMod l.val))),
      (∀ w : ι → ℤ, ∀ᶠ i in atTop, ∀ l : ↥(P i), ∃ g : G i,
        ∀ z : TensorWord ι k → ZMod l.val,
          ρ i l g z = ((intTensorShear k w).map (Int.castRingHom (ZMod l.val))).mulVec z) →
      (∀ᶠ i in atTop, ∀ z : ∀ l : ↥(P i), B i l →ₗ[ZMod l.val] W i l,
        ((univ.filter (fun g : G i => complementEvent (W i) (B i) (h i) (ρ i)
          (groupCount β (y i)) g z)).card : ℝ) / (univ : Finset (G i)).card ≤
          V * stageD β L (y i) ^ (-a)) →
      ∀ᶠ i in atTop, ∀ x : ι → ℂ, ∀ v ∈ equationSpace ℂ (F i),
        tensorShear k x v ∈ equationSpace ℂ (F i) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hu' : 0 < u := lt_of_lt_of_le zero_lt_one (hw.trans hu)
  have hb : 0 < β := lt_trans (by positivity) lower
  have hd : 1 ≤ 2*(k : ℝ)*w := by nlinarith
  have hb' : β < 1 := upper.trans_le (div_le_self zero_le_one hd)
  have hl : 0 < L := lt_trans (by positivity) hlower
  exact window_stable k F y bits hy hbits hrows hb hb' hl ((lt_div_iff₀ hb).mp hupper) V (G:=G)
end Q484.Quant
