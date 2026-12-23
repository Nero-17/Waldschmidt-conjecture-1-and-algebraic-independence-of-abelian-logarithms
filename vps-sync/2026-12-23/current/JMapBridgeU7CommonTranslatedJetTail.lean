import Q484.FourierCut.Summable
import JMapSevenU7TranslatedTorusDecay

open MeasureTheory UnitAddTorus AddCircle Q484.Arch Filter Topology
namespace Q484.FourierCut
noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

/- U7Cut (872–877) 壳尾处调用 u7CommonTranslatedJetTail，令 q = ⌈𝒫 R_s^c₂⌉₊，
H 在 T′ 前固定。须由原尺度消去 hd、cost 并证 L ≤ m²，由实际轴向构造给出
F、g、eta、hloc 及其界。U7Rows (908–918) 的复处共同截断还须将同块各行
识别为这里的 b、k、z 并给出 K、hz、hk。此条件支援不完成上述接合。 -/
theorem u7CommonTranslatedJetTail {q H J : ℕ} {eta K : ℝ}
    (heta : 0 < eta) (ha : 1 ≤ K) (hd : J + d < q)
    {F : (Fin d → ℝ) → ℂ} (hF : Continuous F) (hFb : ∀ y, ‖F y‖ ≤ 1)
    {g : UnitAddTorus (Fin d) → ℂ} (hg : Continuous g) (hgb : ∀ x, ‖g x‖ ≤ (2 : ℝ)^H)
    (hloc : ∀ (x : UnitAddTorus (Fin d)) (i : Fin d) (t : ℝ),
      ∃ (y : Fin d → ℝ) (G : ℂ → ℂ),
        DiffContOnCl ℂ G (Metric.ball (t : ℂ) eta) ∧
        (∀ z ∈ Metric.sphere (t : ℂ) eta, ‖G z‖ ≤ (2 : ℝ)^H) ∧
        axisLine g x i =ᶠ[𝓝 t] (fun s : ℝ => G s) *
          (fun s : ℝ => axesAvg (eta / (2 * q)) q (List.finRange d) F (y + Pi.single i s))) :
    let r := eta / (2 * q)
    let C := (q : ℝ) / eta + 1 / r
    let L := ⌈24 * (q : ℝ) / eta⌉₊
    L = ⌈8 * C⌉₊ ∧ 0 < L ∧
    ((2 : ℝ)^H * (K * (2 * L))^J * (4 * (L : ℝ) + 1)^d ≤ 2^q →
      ∀ (z : (Fin d → ℤ) → Fin d → ℂ), (∀ u i, ‖z u i‖ ≤ K * (shellRadius u : ℝ)) →
      ∀ (b : UnitAddTorus (Fin d)) (k : Fin d → ℕ), (∑ i, k i) ≤ J →
      let a := fun u => mFourierCoeff (fun x => g (x + b)) u *
        ∏ i, z u i ^ k i / ((k i).factorial : ℂ)
      Summable (fun u => ‖a u‖) ∧
        (∑' u, ‖a u‖) - (∑ u ∈ retainedModes d L, ‖a u‖) ≤ (1 / 2 : ℝ)^q) := by
  intro r C L
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : 0 < r := by unfold r; positivity
  have hc : 0 < C := by unfold C; positivity
  have e : 24 * (q : ℝ) / eta = 8 * C := by
    unfold C r
    field_simp
    <;> ring
  have he : L = ⌈8 * C⌉₊ := by unfold L; rw [e]
  have cut : 8 * C ≤ (L : ℝ) := by rw [he]; exact Nat.le_ceil _
  have hl : 0 < L := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) cut)
  refine ⟨he, hl, ?_⟩
  intro cost z hz b k hk a
  let c := mFourierCoeff (fun x => g (x + b))
  have decay := u7TranslatedTorusDecay (q := q) hr heta
    (by positivity : 0 ≤ (2 : ℝ)^H) hF hFb hg hgb hloc
  have hdec : ∀ u, 0 < shellRadius u →
      ‖c u‖ ≤ (2 : ℝ)^H * (C / (shellRadius u : ℝ))^q := by
    intro u hp
    have ne : u ≠ 0 := by
      intro eq
      subst u
      unfold shellRadius at hp
      exact (not_le_of_gt hp) (Finset.sup_le fun i _ => by simp)
    exact ((decay b u).2.2.2 ne).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  have hs : Summable (fun u => ‖a u‖) :=
    fourierJet_summable hl ha hc.le cut cost le_rfl hd c z hz hdec k hk
  refine ⟨hs, ?_⟩
  have hsum : HasSum (fun u => (‖a u‖ : ℂ)) ((∑' u, ‖a u‖ : ℝ) : ℂ) :=
    Complex.hasSum_ofReal.mpr hs.hasSum
  have hshell : ∀ h, ∀ u ∈ freqShell d L h,
      ‖(‖a u‖ : ℂ)‖ ≤ shellJet H J K u * (C / (shellRadius u : ℝ))^q := by
    intro h u hu
    have hp : 0 < shellRadius u :=
      lt_of_le_of_lt (Nat.zero_le _) (mem_freqShell.mp hu).1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    unfold a
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right (hdec u hp) (norm_nonneg _)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (shellJet_coeff hu ha _ (hz u) _ hk) (by positivity)
  have err := retained_error hl (zero_le_one.trans ha) hc.le cut cost le_rfl hd
    (fun u => (‖a u‖ : ℂ)) hsum hshell
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at err
  exact (le_abs_self _).trans err

#print axioms u7CommonTranslatedJetTail
end
end Q484.FourierCut
