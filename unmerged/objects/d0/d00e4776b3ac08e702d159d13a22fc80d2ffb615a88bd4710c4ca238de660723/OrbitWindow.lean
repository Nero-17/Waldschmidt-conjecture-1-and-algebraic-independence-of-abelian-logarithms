import Q484.CMGrid25.OrbitCutoff
import Q484.CMGrid25.OrbitScale
import Q484.Main.PrimeStability
import Q484.CMGrid25.Stability
import Q484.CMGrid25.Budget
import Q484.HeightGrid.OrbitCharts
import Q484.Scales.Assembly
import Q484.HeightGrid.UpperStage
import Q484.Height.MarkedChoice

namespace Q484.Height
open Q484.Main Q484.Criterion Q484.Crystal Q484.Readout Q484.Stopping Q484.Upper Filter
open Q484.Scales
open scoped Classical
variable {I J : Type} [Finite I] [Finite J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4096 in
theorem stopped_stable_of_window_charts (fst snd : J → I) (e n : ℤ) (hn : n ≠ 0)
    (r₀ : ℕ) (w : Col I J → ℂ) (d : ℕ) {b : ℕ} (hb : 0 < b)
    (j : ℕ → ℕ) (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (stop : ∀ᶠ t in atTop, markStopped r₀ d w (cutoff b t) (level b d t) (j t))
    (hpool : ∀ᶠ t in atTop, pool t = primeWindowSet (window b t (j t)))
    {K : Type} [Field K] [NumberField K]
    {L : ℕ → Type} [∀ t, Field (L t)] [∀ t, NumberField (L t)]
    [∀ t, Algebra K (L t)] [∀ t, IsScalarTower ℚ K (L t)]
    [∀ t, FiniteDimensional K (L t)] [∀ t, IsGalois K (L t)]
    [∀ t, Fintype (L t ≃ₐ[K] L t)]
    {seq q : ℕ → ℕ} {k₁ width : ℕ} [∀ t, NeZero (seq t ^ k₁)]
    (hq : ∀ t, q t ∣ (seq t ^ k₁)) (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ (seq t ^ k₁))
    (base : MarkWord I J (2*r₀))
    (σ : ∀ t, (L t ≃ₐ[K] L t) →* CoordinateAut (MarkWord I J (2*r₀)) ((seq t ^ k₁)))
    {a : ℝ}
    (ha : 1 / (b : ℝ) ≤ a) (hk : 2 ≤ k₁) (hw : 0 < width)
    {C₀ E₀ T₀ E₁ : ℝ} (hC₀ : 1 ≤ C₀)
    (hT₀ : C₀+1 < T₀) (hE₀ : C₀ ≤ E₀) (hE₁ : 2 ≤ E₁)
    (fieldC : ℝ) (fieldE size : ℕ)
    (scale : PaperScale seq (fun t => degree b t (j t))) :
    let F := fun t => stageForms (symmetryForms (Col I J) (2*r₀)) (pureCoordinates (2*r₀) w)
      (cutoff b t) (stageError d (level b d t)) (j t)
    let W := fun t (p : ↥(pool t)) => reducedEquationLattice p.val (F t)
    ∀ (B : ∀ t, ∀ p : ↥(pool t), Submodule (ZMod p.val) (MarkWord I J (2*r₀) → ZMod p.val))
      [∀ t, ∀ p : ↥(pool t), Fintype (B t p →ₗ[ZMod p.val] W t p)]
      (h : ∀ t, ∀ p : ↥(pool t), IsCompl (W t p) (B t p)),
      (∀ᶠ t in atTop, ∀ p : ↥(pool t), (n : ZMod p.val) ≠ 0 ∧
        ∀ (u₀ : I → ZMod p.val × ZMod p.val) (c₀ : J → ZMod p.val),
          ∃ g : L t ≃ₐ[K] L t, ∀ y, reduceRepresentation (hd t p) (σ t) g y =
            (Matrix.of (fun i j : MarkWord I J (2*r₀) =>
              ∏ s, markFieldMatrix fst snd (e:ZMod p.val) (n:ZMod p.val) u₀ c₀
                (i s) (j s))).mulVec y) →
      (∀ᶠ t in atTop, ∀ z : ∀ p : ↥(pool t), B t p →ₗ[ZMod p.val] W t p,
        OrbitCharts k₁ width a C₀ E₀ T₀ E₁ fieldC fieldE size (seq t) (degree b t (j t))
          base (pool t) (hq t) (hd t) (F t) (B t) (h t)
          (σ t) (count b t (j t)) (window b t (j t)) z) →
      ∀ᶠ t in atTop, ∀ u₀ c₀, ∀ v ∈ markedStage r₀ w (cutoff b t) (stageError d (level b d t)) (j t),
        tensorAction (2*r₀) (markMatrix fst snd (e:ℂ) (n:ℂ) u₀ c₀) v ∈
          markedStage r₀ w (cutoff b t) (stageError d (level b d t)) (j t) := by
  intro F W B _ h image charts
  have hj : ∀ᶠ t in atTop, j t < d := stop.mono fun _ hs => hs.1
  have hc : 0 < Real.log 2 / 20 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hc1 : Real.log 2 / 20 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have lower : ∀ᶠ t in atTop, ∀ p ∈ pool t, window b t (j t) ≤ p := by
    filter_upwards [hpool] with t he
    rw [he]
    exact fun _ hp => (primeWindow_mem hp).1.le
  have supply : ∀ᶠ t in atTop,
      let y := window b t (j t)
      (∀ p ∈ pool t, p ≤ 2*y) ∧ Real.log 2 / 20 * y / Real.log y ≤ (pool t).card ∧
      16 * count b t (j t) ≤ (pool t).card := by
    filter_upwards [hpool, primeWindow_supply hb hj] with t he hs
    rw [he]
    exact ⟨fun _ hp => (primeWindow_mem hp).2.1, hs⟩
  have hp : ∀ᶠ t in atTop, (pool t).Nonempty := by
    filter_upwards [supply, eventually_ge_atTop 1] with t hs ht
    exact Finset.card_pos.mp (lt_of_lt_of_le (Nat.mul_pos (by decide)
      (show 0 < count b t (j t) from pow_pos ht _)) hs.2.2)
  have many : ∀ q : ℕ, ∀ᶠ t in atTop,
      2*(q + count b t (j t) * (Fintype.card (MarkWord I J (2*r₀))+1)) ≤ (pool t).card :=
    fun q => (orbit_pool_budget hb hc hj pool (supply.mono fun _ hs => hs.2.1)
      q (Fintype.card (MarkWord I J (2*r₀))+1)).mono fun _ hs => hs.1
  have hH : ∀ᶠ t in atTop, ∀ i < j t, cutoff b t i ≤ (2:ℤ)^(count b t (j t)) :=
    (eventually_ge_atTop 1).mono fun _ ht => cm_preceding_cutoff hb ht
  have haPos : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hD : Tendsto (fun t => (degree b t (j t) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (degree_top_stages hb hj)
  have bounds : ∀ᶠ t in atTop, 0 < count b t (j t) ∧ 0 < window b t (j t) ∧
      ∀ p ∈ pool t, window b t (j t) ≤ p := by
    filter_upwards [eventually_ge_atTop 1, lower] with t ht hl
    exact ⟨pow_pos ht _, pow_pos ht _, hl⟩
  obtain ⟨u, x, budget⟩ := marked_node_budget hb hc hc1 ha hj pool supply
  apply markedStage_stable_of_nodes fst snd e n hn r₀ w (cutoff b) (fun t => stageError d (level b d t)) j (fun t => count b t (j t)) pool hH hp many
    (K := K) (L := L) (N := fun t => seq t ^ k₁) (q := q) hq hd base σ
    (fun t => window b t (j t)) (fun t => count b t (j t)) u
    (fun t => 1 / (2 * window b t (j t) : ℝ)) x
    (fun t => (degree b t (j t) : ℝ)) 1 a zero_lt_one haPos hD bounds budget B h image
  filter_upwards [charts, bounds, nodes_of_orbitCharts scale hk hw haPos hC₀ hT₀ hE₀ hE₁
    fieldC fieldE size] with t ht ht' build
  intro z
  exact build base (pool t) (hq t) (hd t) (F t) (B t) (h t) (σ t)
    (count b t (j t)) (window b t (j t)) z ht'.1 ht'.2.1 ht'.2.2 (ht z)

end Q484.Height

