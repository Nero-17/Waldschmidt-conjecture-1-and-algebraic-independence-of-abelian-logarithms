import Q484.JointCrystal.ManyPairRawPriced
import Q484.HeightFull.ChosenDirectPriced
import Q484.Scales.Paper

namespace Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.HeightFull Q484.Smooth Q484.CrystalFull MvPolynomial
open Q484.Scales Filter Q484.Mixed Q484.Local Q484.HeightGrid
open scoped Classical
set_option maxHeartbeats 2600000

theorem manyPairRawBudget {seq Δ : ℕ → ℕ} (paper : PaperScale seq Δ)
    {α : ℝ} (ha : 0 < α) (c : ℝ) (p e : ℕ) [Fact p.Prime] (G : ℝ) (hg : 0 ≤ G) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R := smoothR m
    let P := precision α m (Δ i)
    ∀ B T : ℝ, ((B = m*R^c ∧ T = P) ∨ (B = P*R^c ∧ T = P*R^(c+1))) →
    ∀ d bits J : ℕ, (d:ℝ) ≤ B → (bits:ℝ) ≤ B → (J:ℝ) ≤ B →
      ((bits:ℝ)*Real.log 2+d*(2*Real.log p)+J*(G+e*(2*Real.log p)+Real.log p))/Real.log 2 ≤ T := by
  have hp := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (Fact.out : p.Prime).one_le)
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let C := Real.log 2 + 2*Real.log p + (G+e*(2*Real.log p)+Real.log p)
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [(paper.R_D c (show 0 < 2*α by positivity)).def (div_pos h₂ hC),
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop (C / Real.log 2))]
    with i hs hr
  intro m R P B T hbt d bits J hd hb hj
  have hR : 0 < R := smoothR_pos _
  have hmain : B*C ≤ T*Real.log 2 := by
    rcases hbt with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change ‖R^c‖ ≤ Real.log 2 / C * ‖(Δ i:ℝ)^(2*α)‖ at hs
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),
        abs_of_nonneg (by positivity),div_mul_eq_mul_div] at hs
      have hl := (le_div_iff₀ hC).mp hs
      unfold P precision
      linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) m)]
    · have hl : C ≤ R * Real.log 2 := (div_le_iff₀ h₂).mp hr
      rw [Real.rpow_add_one hR.ne']
      have hP : 0 ≤ P := by unfold P precision; positivity
      linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ P*R^c by positivity)]
  apply (div_le_iff₀ h₂).mpr
  unfold C at hmain
  linarith only [hmain,mul_le_mul_of_nonneg_right hb h₂.le,
    mul_le_mul_of_nonneg_right hd (show 0 ≤ 2*Real.log p by positivity),
    mul_le_mul_of_nonneg_right hj (show 0 ≤ G+e*(2*Real.log p)+Real.log p by positivity)]

variable {S K : Type} [Fintype S] [DecidableEq S] [Field K] [NumberField K]
  {n : ℕ} (h : Fin n ≃ Letter S)
local notation "Lab" => (fun _ : Option S × Fin 2 => Empty)
local notation "Vars" => (Unit × P Lab)

theorem manyPairRawScale (A : Option S → Polynomial K) (t : K) (p : ℕ) [Fact p.Prime]
    {seq Δ : ℕ → ℕ} (paper : PaperScale seq Δ) {α : ℝ} (ha : 0 < α) (c : ℝ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R := smoothR m
    let prec := precision α m (Δ i)
    let W := fun l => frameManyW (fun j => (A j.1).eval t) (fun _ j => Empty.elim j) (manyPairUnit h K l)
    ∀ B T : ℝ, ((B = m*R^c ∧ T = prec) ∨ (B = prec*R^c ∧ T = prec*R^(c+1))) →
    ∀ {F L U I : Type} [Field F] [NumberField F] [Algebra K F] [DecidableEq I]
      [NontriviallyNormedField L] [IsUltrametricDist L] [CharZero L] [NormedAlgebra ℚ_[p] L]
      (σ : F →+* L) {N : ℕ} (_hN : ¬ p ∣ N) (ok : I → Prop) (a : I → Values (F:=F) Lab)
      (_ha : ∀ y, ok y → (a y).X = 0)
      (_hxyz : ∀ y, ok y → ∀ j, ‖12*(N:L)^4*σ ((a y).W j)‖ ≤ 1 ∧
        ‖12*(N:L)^4*σ ((a y).W' j)‖ ≤ 1 ∧ ‖12*(N:L)^4*σ ((a y).B j)‖ ≤ 1)
      (q : U → MvPolynomial Vars K) (J d bits : ℕ) (im : K) (_him : im^2 = -1)
      (_hd : ∀ u, (q u).totalDegree ≤ d)
      (_hq : ∀ u r, ∃ x y : ℤ, (2:K)^bits * (q u).coeff r = (x:K)+(y:K)*im),
      (d:ℝ) ≤ B → (bits:ℝ) ≤ B → (J:ℝ) ≤ B →
      ∀ u x z, ‖σ (productJet J (fun y => jetAtPoint (denom Lab) W q (point (ok y) (a y)) u) x z)‖ ≤ (2:ℝ)^T := by
  obtain ⟨e,G,hG,run⟩ := manyPairRawPriced h A t p
  filter_upwards [manyPairRawBudget paper ha c p e G hG] with i bound
  intro m R prec W B T hbt F L U I _ _ _ _ _ _ _ _ σ N hN ok a hx hxyz q J d bits im him hd hq hd' hb hj u
  rintro ⟨k,y⟩ ⟨r,z⟩
  rw [productJet_blockDiagonal,Matrix.blockDiagonal_apply]
  by_cases hy : y = z
  · subst z
    simp only [ite_true,Matrix.of_apply]
    split
    · exact (run σ hN (ok y) (a y) (hx y) (hxyz y) q J d bits im him hd hq u (k.val-r.val)
        ((Finset.sum_le_sum (fun j _ => Nat.sub_le (k.val j) (r.val j))).trans k.property.le)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (bound B T hbt d bits J hd' hb hj))
    simp <;> positivity
  simp [hy] <;> positivity

#print axioms manyPairRawBudget
#print axioms manyPairRawScale
end Q484.JointCrystal
