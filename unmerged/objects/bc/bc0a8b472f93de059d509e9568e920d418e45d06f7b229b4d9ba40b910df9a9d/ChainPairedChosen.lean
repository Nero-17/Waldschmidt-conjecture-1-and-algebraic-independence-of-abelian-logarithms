import Q484.SingleCrystal.ChainPairedInput
import Q484.SingleCrystal.ChainPowerParameters
import Q484.SingleCrystal.ChainTowerPlaces
namespace Q484.JointCrystal
open Q484.Local Q484.Crystal Q484.Height Q484.Scales Q484.MovingCompare Q484.Smooth Filter NumberField
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem curvePairedChosen {K Ω M : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    [LinearOrder M] [Fintype M]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {m degree : ℕ → ℕ} (scale : PaperScale m degree) {k : ℕ} (hk : 0 < k)
    (tower : ℕ → IntermediateField K Ω) {a : ℕ}
    (size : ∀ᶠ j in atTop, Module.finrank K (tower j) ≤ (m j ^ k)^a)
    {d : ℕ} (h : Fin d ≃ Col M (PairIndex M))
    (L cap₁ cap₂ c₁ c₂ : ℕ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ c : ℕ, ∀ᶠ j in atTop,
    let N := m j ^ k
    let R := smoothR (m j)
    ∀ [NeZero N] [NumberField (tower j)] [FiniteDimensional K (tower j)]
      {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
      (fw : complexBallApproximation (tower j)) (hsz : Fintype.card P = ⌈R^31⌉₊^2),
    let recv := receivingPlaces (tower j) place
    ∃ q : ℕ, 3*(2*c₁)*(q*L) ≤ N^2 ∧ q*L*3 ≤ ⌊(N:ℝ)^ε₁⌋₊ ∧
      3*(2*c₂)*(q*L) ≤ N^2 ∧ q*L*3 ≤ ⌊(N:ℝ)^ε₂⌋₊ ∧
    ∀ {S T D : Type} [Fintype D] [DecidableEq D] {exponent : ℕ},
    let Y := D × Multiplicative (Fin d → ZMod N)
    ∀ (x : S → Matrix Y Y (tower j)) (y : T → Matrix Y Y (tower j)),
    Nonempty (CurveHalf P N 1 cap₁ (L*3) q (curveSampleEmbed h) recv (m j) exponent R x) →
    Nonempty (CurveHalf P N 1 cap₂ (L*3) q (curveSampleEmbed (h.trans manyNodeSwap)) recv (m j) exponent R y) →
    Nonempty (CurveShiftInput (m j) (exponent+1) c R (Sum.elim x y)) := by
  let T₀ := CurveBoxBlock M
  obtain ⟨c,hcT,hcL,run⟩ := curve_power_parameters scale hk (lt_min hε₁ hε₂)
    (a+1) d (2*L) (max c₁ c₂) (Fintype.card T₀) (cap₁+cap₂)
  refine ⟨c,?_⟩
  filter_upwards [run,curveTowerPlacesEventually p place scale hk tower size,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2)] with j hj hplaces hR
  intro N R _ _ _ P _ _ _ fw hsz recv
  obtain ⟨q,hq,hc,hi,hp,ht,hf,ha⟩ := hj
  have hn : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have eq : q*(2*L) = 2*q*L := by ring
  rw [eq] at hf ha
  have htest (b : ℕ) (h : b ≤ max c₁ c₂) : 3*(2*b)*(2*q*L) ≤ N^2 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))).trans hf
  have harch (ε : ℝ) (h : min ε₁ ε₂ ≤ ε) : 2*q*L*3 ≤ ⌊(N:ℝ)^ε⌋₊ :=
    ha.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn h))
  refine ⟨2*q,htest _ (le_max_left _ _),harch _ (min_le_left _ _),
    htest _ (le_max_right _ _),harch _ (min_le_right _ _),?_⟩
  intro S T D _ _ exponent Y x y hx hy
  refine curvePairedInput (curveBlockSwap M) (curveEmbedSwap h) hx.some hy.some fw hsz hR
    (NeZero.pos _) (by decide) (by simp [Fintype.card_fun,ZMod.card]) hq ?_ (by simpa only [mul_one] using hcT) ?_ ?_ ?_ ?_
  · rw [hsz]; exact hc
  · omega
  · rw [hsz]; exact hi
  · rw [hsz,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact hp.trans_le (Nat.le_self_pow (by simp [CurveBoxBlock]) _)
  · rw [hsz,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact ht _ hplaces

#print axioms curvePairedChosen
end Q484.JointCrystal
