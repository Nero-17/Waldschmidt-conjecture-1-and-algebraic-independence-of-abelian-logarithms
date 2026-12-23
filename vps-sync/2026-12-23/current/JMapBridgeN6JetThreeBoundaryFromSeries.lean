import JMapBridgeN6PaperJetDimensionBudget

namespace Q484.Arch
open Q484.Smooth
set_option maxHeartbeats 2400000

def N6JetRadiusSeries {d : ℕ} (r : ℝ) (a : (Fin d → ℕ) → ℂ)
    (f : (Fin d → ℂ) → ℂ) : Prop :=
  Summable (fun j => ‖a j * (r : ℂ) ^ (∑ i, j i)‖) ∧
  ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ = 1) →
    HasSum (fun j => a j * (r : ℂ) ^ (∑ i, j i) * ∏ i, z i ^ j i) (f z)

theorem n6JetRadiusSeriesSub {d B : ℕ} {r : ℝ} {a b : (Fin d → ℕ) → ℂ}
    {f g : (Fin d → ℂ) → ℂ} (ha : N6JetRadiusSeries r a f)
    (hb : N6JetRadiusSeries r b g)
    (hfg : ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ = 1) → ‖f z - g z‖ ≤ (2 : ℝ)^(-(B:ℤ))) :
    N6JetBoundary r B a b (fun z => f z - g z) := by
  refine ⟨?_, ?_, hfg⟩
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (ha.1.add hb.1)
    intro j
    rw [sub_mul]
    exact norm_sub_le _ _
  · intro z hz
    simpa only [sub_mul] using (ha.2 z hz).sub (hb.2 z hz)

/- N6Jet, TeX 868. At the jet operator estimate substitute the actual
   original, section, truncated and rounded series for (a,f), (b,g),
   (c,u), (e,v). Discharge ha through he on their common radius and
   hfg, hgu, huv with the three pointwise errors there. Supply d,J,hd
   from the jet space and hr,hr',hh,hb from the tube and precision choices.
   Recheck the call with those original inputs. -/
theorem n6JetThreeBoundaryFromSeries (d J : ℕ) (hd : 0 < d)
    (a b c e : (Fin d → ℕ) → ℂ) (f g u v : (Fin d → ℂ) → ℂ)
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1)
    (h B T : ℕ) (hh : 1/r ≤ 2^h)
    (hb : T + d * Nat.clog 2 (J+d) + h*J + 2 ≤ B)
    (ha : N6JetRadiusSeries r a f) (hbg : N6JetRadiusSeries r b g)
    (hc : N6JetRadiusSeries r c u) (he : N6JetRadiusSeries r e v)
    (hfg : ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ = 1) → ‖f z - g z‖ ≤ (2 : ℝ)^(-(B:ℤ)))
    (hgu : ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ = 1) → ‖g z - u z‖ ≤ (2 : ℝ)^(-(B:ℤ)))
    (huv : ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ = 1) → ‖u z - v z‖ ≤ (2 : ℝ)^(-(B:ℤ))) :
    let S := jetIndices d J
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S a) -
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S e)‖ ≤
      (2 : ℝ)^(-(T:ℤ)) := by
  exact n6PaperJetDimensionBudget d J hd a b c e
    (fun z => f z - g z) (fun z => g z - u z) (fun z => u z - v z)
    r hr hr' h B T hh hb (n6JetRadiusSeriesSub ha hbg hfg)
    (n6JetRadiusSeriesSub hbg hc hgu) (n6JetRadiusSeriesSub hc he huv)

#print axioms n6JetThreeBoundaryFromSeries
end Q484.Arch
