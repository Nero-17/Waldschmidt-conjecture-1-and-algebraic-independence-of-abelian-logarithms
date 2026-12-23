import JMapBridgeN6ThreeLossJetBudget
import Q484.Smooth.JetLayers
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log

namespace Q484.Arch
open Q484.Smooth
set_option maxHeartbeats 2400000

theorem n6PaperJetCard (d J : ℕ) (hd : 0 < d) :
    (jetIndices d J).card = (J+d-1).choose d ∧
    (J+d-1).choose d ≤ (J+d)^d ∧
    (J+d)^d ≤ 2^(d * Nat.clog 2 (J+d)) := by
  refine ⟨jetIndices_card d J hd, ?_, ?_⟩
  · exact (Nat.choose_le_pow (J+d-1) d).trans
      (Nat.pow_le_pow_left (Nat.sub_le (J+d) 1) d)
  · rw [Nat.mul_comm d (Nat.clog 2 (J+d)), pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (J+d)) d

/- N6Jet, line 868, operator-norm estimate after the three approximations.
   Instantiate d,J with the original tangent dimension and jet cutoff,
   a,b,c,e with the original, section, truncated and rounded coefficients.
   Supply ab,f from the section error, bc,g from the Taylor tail, and ce,u
   from Gaussian dyadic rounding, including their boundary sums on the
   same radius r. Discharge hr,hr',hh with the actual disk and h, and hb
   with the chosen precision B and target T. Those geometric boundary
   estimates and the original scale comparison remain to be supplied. -/
theorem n6PaperJetDimensionBudget (d J : ℕ) (hd : 0 < d)
    (a b c e : (Fin d → ℕ) → ℂ) (f g u : (Fin d → ℂ) → ℂ)
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1)
    (h B T : ℕ) (hh : 1/r ≤ 2^h)
    (hb : T + d * Nat.clog 2 (J+d) + h*J + 2 ≤ B)
    (ab : N6JetBoundary r B a b f) (bc : N6JetBoundary r B b c g)
    (ce : N6JetBoundary r B c e u) :
    let S := jetIndices d J
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S a) -
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S e)‖ ≤
      (2 : ℝ)^(-(T:ℤ)) := by
  intro S
  obtain ⟨card,comb,bits⟩ := n6PaperJetCard d J hd
  have hs : S.card ≤ 2^(d * Nat.clog 2 (J+d)) := card.le.trans (comb.trans bits)
  have hj : ∀ k ∈ S, (∑ i, k i) ≤ J :=
    fun k hk => ((mem_jetIndices d J k).mp hk).le
  exact n6ThreeLossJetBudget S a b c e f g u J (d * Nat.clog 2 (J+d))
    h B T hj r hr hr' hs hh hb ab bc ce

#print axioms n6PaperJetCard
#print axioms n6PaperJetDimensionBudget
end Q484.Arch
