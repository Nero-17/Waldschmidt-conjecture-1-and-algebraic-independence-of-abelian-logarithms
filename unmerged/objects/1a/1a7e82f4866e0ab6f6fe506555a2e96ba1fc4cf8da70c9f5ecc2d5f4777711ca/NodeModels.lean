import Q484.JointCrystal.CurveStableData
import Q484.JointCrystal.CurveStableSelected
import Q484.JointCrystal.CurveDenseStage

import Q484.JointCrystal.CurveBoxCoefficients
import Q484.JointCrystal.CurveStableColumn
import Q484.SingleCrystal.ChainEvent

namespace Q484.SingleCrystal
open Q484.JointCrystal Q484.MovingCompare Finset
open Q484.Main (primeWindow_mem primeWindowSet primeWindow_supply)
open scoped Classical
open Q484.Crystal Q484.Stopping Q484.Height Q484.Upper Q484.Criterion
open Q484.General Q484.Scales Filter
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {k : ℕ}
local notation "Wrd" => FrameWord I (PairIndex I)

structure CurveOrbitModels (e₀ : ℤ) (e : Wrd k) (x : Wrd k → ℂ)
    (initial : Set (Wrd k → ℤ)) (k₀ b d : ℕ) (j q : ℕ → ℕ) (P : ℕ → Finset ℕ) where
  [primes : ∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
  a : ℝ
  ha : 1 / (b : ℝ) ≤ a
  C : ℝ
  hC : 0 < C
  deg : ℕ
  K : Type
  [fieldK : Field K]
  [nfK : NumberField K]
  L : ℕ → Type
  [fieldL : ∀ r, Field (L r)]
  [nfL : ∀ r, NumberField (L r)]
  [alg : ∀ r, Algebra K (L r)]
  [tower : ∀ r, IsScalarTower ℚ K (L r)]
  [dim : ∀ r, FiniteDimensional K (L r)]
  [gal : ∀ r, IsGalois K (L r)]
  [fin : ∀ r, Fintype (L r ≃ₐ[K] L r)]
  B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (Wrd k → ZMod l.val)
  [maps : ∀ r, ∀ l : ↥(P r), Fintype (B r l →ₗ[ZMod l.val] reducedEquationLattice l.val
    (stageSystem x initial d (level b d) (cutoff b) r (j r)))]
  h : ∀ r, ∀ l : ↥(P r), IsCompl (reducedEquationLattice l.val
    (stageSystem x initial d (level b d) (cutoff b) r (j r))) (B r l)
  ρ : ∀ r, ∀ l : ↥(P r), (L r ≃ₐ[K] L r) →* CoordinateAut (Wrd k) l.val
  models :
    let F := fun r => stageSystem x initial d (level b d) (cutoff b) r (j r)
    let N := fun r => (Q484.Main.sampledIndex (F r) (P r) (q r))^k₀
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r)
        (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ∃ σ : (L r ≃ₐ[K] L r) →* CoordinateAut (Wrd k) (N r),
          (∀ l, ρ r l = reduceRepresentation (hdv l) σ) ∧
          Nonempty (ActualColumnImage I k e₀ (P r) hdv σ) ∧
          Q484.Local.complexBallApproximation (L r) ∧
          let m := Q484.Main.sampledIndex (F r) (P r) (q r)
          let event := fun g : L r ≃ₐ[K] L r =>
            complementEvent (W r) (B r) (h r) (ρ r) (Q484.Scales.count b r (j r)) g z
          (badSet event).Nonempty → Nonempty (OrbitStream event (auxU k₀ m) m deg
            ((m : ℝ)*smoothR m^C) (smoothR m) (precision a m (degree b r (j r))))

theorem CurveOrbitModels.tests {e₀ : ℤ} {e : Wrd k} {x : Wrd k → ℂ}
    {initial : Set (Wrd k → ℤ)} {k₀ p b d : ℕ} {j q : ℕ → ℕ} {P : ℕ → Finset ℕ}
    (C : CurveOrbitModels e₀ e x initial k₀ b d j q P)
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e x initial k₀ p b d r (j r) (q r) (P r))
    (R T : ℕ) (hd : d = Fintype.card (Wrd k))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ᶠ r in atTop, let y := window b r (j r); P r ⊆ Q484.Main.primeWindowSet y ∧
      δ * ((Q484.Main.primeWindowSet y).card : ℝ) ≤ ((P r).card : ℝ))
    (hb : 0 < b) (hk : 0 < k₀) {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ) :
    ∀ᶠ r in atTop, ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧
      R * prevBits b r (j r) + T < S.card ∧
      curveTests (fun a : PairIndex I => a.val.1) (fun a => a.val.2) e₀ k
        (stageSystem x initial d (level b d) (cutoff b) r (j r)) S := by
  cases C with
  | mk a ha c hc deg K L B h ρ models =>
    let F := fun r => Q484.General.stageSystem x initial d (level b d) (cutoff b) r (j r)
    let N := fun r => (Q484.Main.sampledIndex (F r) (P r) (q r))^k₀
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    have hj := sel.mono fun _ hr => hr.stage
    have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
    have upper : ∀ᶠ r in atTop, ∀ z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l,
        ((univ.filter (fun g : L r ≃ₐ[K] L r =>
          complementEvent (W r) (B r) (h r) (ρ r)
            (Q484.Scales.count b r (j r)) g z)).card : ℝ) /
          (univ : Finset (L r ≃ₐ[K] L r)).card ≤
            (Module.finrank ℚ K : ℝ) * (degree b r (j r) : ℝ)^(-a) := by
      filter_upwards [sel,models,eventually_gt_atTop 0,
        eventual_complement_upper (curveBoxScales hb sel) hk
          ha0 hc deg] with r hs hm hr bound
      intro z
      obtain ⟨_,_,_,_,_,hN,haux,hdv,_⟩ := hs.sampling
      letI : NeZero (N r) := ⟨Nat.ne_of_gt hN⟩
      obtain ⟨_,_,_,fw,stream⟩ := hm haux hdv z
      have ht : 0 < Q484.Scales.count b r (j r) := pow_pos hr _
      refine (bound (F := K) (K := L r) planes fw
        (fun g => complementEvent (W r) (B r) (h r) (ρ r)
          (Q484.Scales.count b r (j r)) g z) ?_ stream).2.le
      intro g hg hg1
      subst g
      exact complementEvent_not_one (W r) (B r) (h r) (ρ r) ht z hg
    have stable : ∀ᶠ r in atTop, ∃ U ⊆ P r, T + R * prevBits b r (j r) < U.card ∧
        ∀ p : ↥(P r), p.val ∈ U → ∀ g : L r ≃ₐ[K] L r,
        ∀ y ∈ equationSpace (ZMod p.val) (F r),
          ρ r p g y ∈ equationSpace (ZMod p.val) (F r) := by
      have hm := eventually_prime_set hb hj hδ P (by
        filter_upwards [hp] with r hr
        exact ⟨fun p h => ⟨(primeWindow_mem (hr.1 h)).1.le,(primeWindow_mem (hr.1 h)).2.1⟩,
          fun p h => (primeWindow_mem (hr.1 h)).2.2,hr.2⟩)
      have hpos : 0 < Real.log 2 / 20 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
      have hle : Real.log 2 / 20 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
      refine curve_stable_dense F (fun r => T + R * prevBits b r (j r)) hd hj
        (sel.mono fun _ hr => hr.rows) hb ha (Module.finrank ℚ K : ℝ) P
        (mul_pos hδ hpos) (mul_le_one₀ hδ1 hpos.le hle) ?_ ?_ B h ρ upper
      · filter_upwards [hp,hm,primeWindow_supply hb hj] with r hh hm' hw
        refine ⟨fun p h => (primeWindow_mem (hh.1 h)).2.1,?_,hm'.1⟩
        rw [mul_assoc δ, mul_div_assoc δ]
        exact (mul_le_mul_of_nonneg_left hw.1 hδ.le).trans hh.2
      · filter_upwards [hm, eventually_ge_atTop (d*d+T+d+R+1)] with r hr hlarge
        have hr1 : 1 ≤ r := by omega
        have hcount : r ≤ Q484.Scales.count b r (j r) := by
          simpa [Q484.Scales.count] using Nat.pow_le_pow_right hr1
            (show 1 ≤ step b (j r) from step_pos hb _)
        have hmul : prevBits b r (j r) * (d + R) ≤ Q484.Scales.count b r (j r) :=
          (Nat.mul_le_mul_left _ (show d + R ≤ r by omega)).trans (Nat.div_mul_le_self _ _)
        have hc := hr.1
        rw [Nat.mul_add, Nat.mul_comm _ R] at hmul
        rw [Nat.add_mul]
        omega

    filter_upwards [sel,models,stable] with r hs hm ht
    obtain ⟨_,_,_,_,_,hN,haux,hdv,_⟩ := hs.sampling
    letI : NeZero (N r) := ⟨Nat.ne_of_gt hN⟩
    obtain ⟨σ,he,⟨col⟩,_⟩ := hm haux hdv 0
    apply col.tests
    rw [show ρ r = fun l => reduceRepresentation (hdv l) σ from funext he] at ht
    rwa [Nat.add_comm]

end Q484.SingleCrystal
