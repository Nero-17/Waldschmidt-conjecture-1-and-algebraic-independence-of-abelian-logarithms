import Q484.QuantFull.RawOrbit
import Q484.Scales.Paper
namespace Q484.QuantTheta
open Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
open Q484.Main Q484.Readout Q484.Stopping
open scoped Fin.CommRing
variable {d N J m L H bits R : ℕ} [NeZero N] {U : Type} [Fintype U] [DecidableEq U] {F : Type} [Field F]
    {Γ E : Type} [Group Γ] [AddCommGroup E] [DistribMulAction Γ E]
    (e : Fin d ≃ Letter U)
    (label : (U → ZMod N) →+ E) (hi : Function.Injective label)
    (ho : ∀ t : E, N • t = 0 → ∃ v, label v = t)
    (Q : E) (hf : ∀ gal₀ : Γ, gal₀ • (N • Q) = N • Q)
local notation "A" => FullGrid U N
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "X" => JetIndex d J × G
local notation "I" => JetIndex d J × (Fin d → Fin N)
local notation "Y" => JetIndex d J × A



theorem rawOrbitIncrease (g : Γ) (τ : F →+* ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) (a : A → (Fin d → ℕ) → F)
    {ε W W' : ℝ} (hw : W ≤ W')
    (h : RawOrbit e label hi ho Q hf J m L R g τ M a ε W) :
    RawOrbit e label hi ho Q hf J m L R g τ M a ε W' := by
  obtain ⟨chart,cut,keep,S,eta,H,bits,f,hc,hu,hr,he,hW,rest⟩ := h
  exact ⟨chart,cut,keep,S,eta,H,bits,f,hc,hu,hr,he,hW.trans hw,rest⟩

theorem towerSide {P r s c : ℝ} (hp : 1 ≤ P) (hr : 6 ≤ r)
    (hs : 0 ≤ s) (hc : s + 41 ≤ c) :
    ((3 * (⌈P * r^s⌉₊ * ⌊r⌋₊^40) : ℕ) : ℝ) ≤ P * r^c := by
  have hr₁ : 1 ≤ r := by linarith
  have hr₀ : 0 < r := by linarith
  have hP : 0 < P := by linarith
  have h := one_le_mul_of_one_le_of_one_le hp (Real.one_le_rpow hr₁ hs)
  have hceil : (⌈P * r^s⌉₊ : ℝ) ≤ 2 * (P * r^s) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ P * r^s by positivity)]
  push_cast
  calc
    _ ≤ 3 * ((2 * (P * r^s)) * r^40) := by
      gcongr
      exact Nat.floor_le hr₀.le
    _ = P * r^s * r^40 * 6 := by ring
    _ ≤ P * r^s * r^40 * r := by gcongr
    _ = P * r^(s+41) := by
      rw [Real.rpow_add hr₀, show (41:ℝ) = ↑(41:ℕ) by norm_num,
        Real.rpow_natCast, pow_succ]
      ring
    _ ≤ P * r^c := by gcongr

open Filter Q484.Scales
theorem eventualTowerSide {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {α s : ℝ} (ha : 0 ≤ α) (hs : 0 ≤ s) :
    ∀ᶠ j in atTop, let P := precision α (seq j) (deg j)
                   let r := smoothR (seq j)
                   1 ≤ P ∧ 1 ≤ r ∧ ∀ c : ℝ, s+41 ≤ c →
                     ((3 * (⌈P * r^s⌉₊ * ⌊r⌋₊^40) : ℕ) : ℝ) ≤ P * r^c := by
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 6)] with j hm hd hr
  intro P r
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
    (Real.one_le_rpow (by exact_mod_cast hd) (by positivity))
  have hr' : 6 ≤ r := hr
  exact ⟨hP,by linarith,fun _ hc => towerSide hP hr' hs hc⟩

#print axioms eventualTowerSide
end Q484.QuantTheta
