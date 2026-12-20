import Q484.JointCrystal.ManyPairRawPriced
import Q484.HeightFull.ChosenDirectPriced
import Q484.Scales.Paper
namespace Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.HeightFull Q484.Smooth Q484.CrystalFull MvPolynomial
open Q484.Scales Filter Q484.Mixed Q484.Local Q484.HeightGrid
open scoped Classical
set_option maxHeartbeats 2600000

variable {S K : Type} [Fintype S] [DecidableEq S] [Field K] [NumberField K]
  {n : ℕ} (h : Fin n ≃ Letter S)
local notation "Lab" => (fun _ : Option S × Fin 2 => Empty)
local notation "Vars" => (Unit × P Lab)

theorem manyPairRawScaleSmall (A : Option S → Polynomial K) (t : K) (p : ℕ) [Fact p.Prime]
    {seq Δ : ℕ → ℕ} (paper : PaperScale seq Δ) (c : ℝ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R := smoothR m
    let B := (m:ℝ)*R^c
    let T := (m:ℝ)*R^(c+1)
    let W := fun l => frameManyW (fun j => (A j.1).eval t) (fun _ j => Empty.elim j) (manyPairUnit h K l)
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
  have hp := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (Fact.out : p.Prime).one_le)
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let C := Real.log 2 + 2*Real.log p + (G+e*(2*Real.log p)+Real.log p)
  filter_upwards [(smooth_top.comp paper.m_top).eventually (eventually_ge_atTop (C / Real.log 2))]
    with i hr
  intro m R B T W F L U I _ _ _ _ _ _ _ _ σ N hN ok a hx hxyz q J d bits im him hd hq hd' hb hj u
  have hR : 0 < R := smoothR_pos _
  have hmain : B*C ≤ T*Real.log 2 := by
    have hl : C ≤ R * Real.log 2 := (div_le_iff₀ h₂).mp hr
    unfold T B
    rw [Real.rpow_add_one hR.ne']
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ (m:ℝ)*R^c by positivity)]
  have bound : ((bits:ℝ)*Real.log 2+d*(2*Real.log p)+J*(G+e*(2*Real.log p)+Real.log p))/Real.log 2 ≤ T := by
    apply (div_le_iff₀ h₂).mpr
    unfold C at hmain
    linarith only [hmain,mul_le_mul_of_nonneg_right hb h₂.le,
      mul_le_mul_of_nonneg_right hd' (show 0 ≤ 2*Real.log p by positivity),
      mul_le_mul_of_nonneg_right hj (show 0 ≤ G+e*(2*Real.log p)+Real.log p by positivity)]
  rintro ⟨k,y⟩ ⟨r,z⟩
  rw [productJet_blockDiagonal,Matrix.blockDiagonal_apply]
  by_cases hy : y = z
  · subst z
    simp only [ite_true,Matrix.of_apply]
    split
    · exact (run σ hN (ok y) (a y) (hx y) (hxyz y) q J d bits im him hd hq u (k.val-r.val)
        ((Finset.sum_le_sum (fun j _ => Nat.sub_le (k.val j) (r.val j))).trans k.property.le)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) bound)
    simp <;> positivity
  simp [hy] <;> positivity


#print axioms manyPairRawScaleSmall
end Q484.JointCrystal


