import JMapSevenN8
import Q484.Local25.JetCoefficient
import Q484.Local.GroupRankRational
import Q484.AddChange.IntegerCost

namespace Q484.Local
open NumberField Module
open scoped NumberField
noncomputable section
variable {F : Type} [Field F] [NumberField F]

def u8IntegerBits (n : ℕ) (v : FinitePlace F) : ℝ :=
  Real.logb 2 (groupRankAbs v (n : F))⁻¹

theorem u8IntegerCost (n : ℕ) (hn : 0 < n) :
    (∀ v : FinitePlace F, 0 ≤ u8IntegerBits n v ∧
      u8IntegerBits n v ≤ Real.logb 2 n ∧
      (groupRankAbs v (n : F))⁻¹ = (2 : ℝ) ^ u8IntegerBits n v) ∧
    ∀ s : Finset (FinitePlace F),
      ∑ v ∈ s, groupRankDegree v / finrank ℚ F * u8IntegerBits n v ≤ Real.logb 2 n := by
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have pos (v : FinitePlace F) : 0 < v (n : F) :=
    lt_of_le_of_ne (NonnegHomClass.apply_nonneg v _) ((map_ne_zero v).mpr
      (show (n : F) ≠ 0 by exact_mod_cast hn.ne')).symm
  constructor
  · intro v
    obtain ⟨w,hw⟩ := groupRankAbs_rat v
    have rat : groupRankAbs v (n : F) = w (n : ℚ) := by simpa using hw (n : ℚ)
    have unitCost := Q484.AddChange.integerCost_le n hn ({w} : Finset (FinitePlace ℚ))
    have upper : Real.log ((w (n : ℚ))⁻¹) ≤ Real.log n := by simpa using unitCost
    have vp : 0 < groupRankAbs v (n : F) := Real.rpow_pos_of_pos (pos v) _
    refine ⟨?_,?_,(Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (inv_pos.mpr vp)).symm⟩
    · rw [u8IntegerBits, rat, Real.logb]
      exact div_nonneg (Q484.AddChange.integerLog_nonneg n w) h₂.le
    · rw [u8IntegerBits, rat, Real.logb, Real.logb]
      exact div_le_div_of_nonneg_right upper h₂.le
  · intro s
    calc
      _ = (∑ v ∈ s, Real.log ((v (n : F))⁻¹) / finrank ℚ F) / Real.log 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [u8IntegerBits, Real.logb, groupRankAbs, Real.log_inv,
          Real.log_rpow (pos v), Real.log_inv]
        have hdeg := (groupRankDegree_pos v).ne'
        have hfin : (finrank ℚ F : ℝ) ≠ 0 := by
          exact_mod_cast (show 0 < finrank ℚ F from Module.finrank_pos).ne'
        field_simp <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (Q484.AddChange.integerCost_le n hn s) h₂.le

private theorem u8CostJoin (P : F → Prop)
    (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ) (H₀ : ℝ)
    (hb : ∀ v, 0 ≤ b v) (ha : ∀ v, 0 ≤ a v)
    (total : ∀ s : Finset (FinitePlace F),
      (∑ v ∈ s, groupRankDegree v / finrank ℚ F * b v) +
        (∑ v : InfinitePlace F, (v.mult : ℝ) / finrank ℚ F * a v) ≤ H₀)
    (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (A : ℝ) (hA : 0 ≤ A)
    (fin : ∀ (v : FinitePlace F) x, P x → groupRankAbs v x ≤
      max (groupRankAbs v (n : F))⁻¹ ((2 : ℝ) ^ b v * (groupRankAbs v (k : F))⁻¹))
    (arch : ∀ (v : InfinitePlace F) x, P x →
      ‖v.embedding x‖ ≤ (2 : ℝ) ^ a v * (2 : ℝ) ^ A) :
    groupRankHeight P (H₀ + Real.logb 2 n + Real.logb 2 k + A) ∧
    ∀ (v : FinitePlace F) x, P x →
      groupRankAbs v x ≤ (2 : ℝ) ^ (b v + Real.logb 2 n + Real.logb 2 k) := by
  obtain ⟨dn,sn⟩ := u8IntegerCost (F := F) n hn
  obtain ⟨dk,sk⟩ := u8IntegerCost (F := F) k hk
  have localFin (v : FinitePlace F) (x : F) (hx : P x) :
      groupRankAbs v x ≤ (2 : ℝ) ^ (b v + u8IntegerBits n v + u8IntegerBits k v) := by
    apply (fin v x hx).trans
    rw [(dn v).2.2, (dk v).2.2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply max_le
    · apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      linarith [(hb v), (dk v).1]
    · apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      linarith [(dn v).1]
  constructor
  · refine ⟨fun v => b v + u8IntegerBits n v + u8IntegerBits k v, fun v => a v + A,
      fun v => add_nonneg (add_nonneg (hb v) (dn v).1) (dk v).1,
      fun v => add_nonneg (ha v) hA, localFin, ?_, ?_⟩
    · intro v x hx
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      exact arch v x hx
    · intro s
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, infinite_weight_normalized, one_mul]
      linarith only [total s, sn s, sk s]
  · intro v x hx
    exact (localFin v x hx).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (add_le_add (add_le_add le_rfl (dn v).2.1) (dk v).2.1))

variable {G D S : Type} [Fintype G] [Fintype D]
  {t : G → ℕ}
set_option maxHeartbeats 2400000 in
theorem u8NormalizedCommonCost {I : Type} [DecidableEq G] [Fintype I] [DecidableEq I]
    [DecidableEq D] (fw : fullBallApproximation F)
    (T c : ℕ) (hT : 1 ≤ T) (ht : ∀ g, t g ≤ T)
    (idx : I ≃ Σ g, Fin (t g) × D)
    (raw : S → ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F)
    (block : ∀ g u (i j : Fin (t g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    (H : ℝ) (hh : 0 ≤ H)
    (hrow : ∀ g i, groupRankHeight (F := F)
      (fun z => ∃ u k r, raw u g (i,k) (i,r) = z) H)
    (b : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ)
    (bad : ∀ g, FinitePlace F → Finset (Fin (t g)))
    (bad' : ∀ g, InfinitePlace F → Finset (Fin (t g)))
    (hc : ∀ g l, (bad g l).card ≤ c) (hc' : ∀ g l, (bad' g l).card ≤ c)
    (reg : ∀ g (l : FinitePlace F) u i, i ∉ bad g l → ∀ k r,
      max 1 (groupRankAbs l (raw u g (i,k) (i,r))) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ g (l : InfinitePlace F) u i, i ∉ bad' g l → ∀ k r,
      max 1 ‖l.embedding (raw u g (i,k) (i,r))‖ ≤ (2 : ℝ) ^ a l)
    (H₀ : ℝ) (hb : ∀ v, 0 ≤ b v) (ha : ∀ v, 0 ≤ a v)
    (total : ∀ s : Finset (FinitePlace F),
      (∑ v ∈ s, groupRankDegree v / finrank ℚ F * b v) +
        (∑ v : InfinitePlace F, (v.mult : ℝ) / finrank ℚ F * a v) ≤ H₀) :
    let B := ⌈(T : ℝ) * H + Real.logb 2 ((finrank ℚ F : ℝ) * Q484.Division.rootDiscr F)⌉₊ + 1
    ∃ C : Matrix I I F, ∃ blocks : ∀ g, Matrix (Fin (t g) × D) (Fin (t g) × D) F,
      C = sumGrid idx blocks ∧
      (∀ g, (1 - blocks g).rank ≤ c * Fintype.card D) ∧
      (1 - C).rank ≤ (∑ _g : G, c * Fintype.card D) ∧
      groupRankHeight (F := F) (fun z => ∃ u i j, (sumGrid idx (raw u) * C) i j = z)
        (H₀ + B + c * Real.logb 2 T.factorial + ((3*c+2 : ℕ) : ℝ) * Real.logb 2 (2 * T)) ∧
      (∀ (v : FinitePlace F) u i j, groupRankAbs v ((sumGrid idx (raw u) * C) i j) ≤
        (2 : ℝ) ^ (b v + B + c * Real.logb 2 T.factorial)) ∧
      ∀ (s : Finset S) (x : S → F),
        ((∑ u ∈ s, x u • sumGrid idx (raw u)) -
          ∑ u ∈ s, x u • (sumGrid idx (raw u) * C)).rank ≤
            ∑ _g : G, c * Fintype.card D := by
  intro B
  obtain ⟨C,blocks,eq,hr,htot,_,fin,arch⟩ :=
    n8CommonRightFactor fw T c hT ht idx raw block H hh hrow b a bad bad' hc hc' reg reg'
  let P := fun z : F => ∃ u i j, (sumGrid idx (raw u) * C) i j = z
  let A := ((3*c+2 : ℕ) : ℝ) * Real.logb 2 (2 * (T : ℝ))
  have ht' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hpos : 0 < 2 * (T : ℝ) := by linarith
  have hA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _)
    (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith))
  have haeq : (2 : ℝ) ^ A = (2 * (T : ℝ)) ^ (3*c+2) := by
    unfold A
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hpos, Real.rpow_natCast]
  have hf : 0 < T.factorial ^ c := pow_pos (Nat.factorial_pos _) _
  have both := u8CostJoin P b a H₀ hb ha total (2^B) (T.factorial^c)
    (by positivity) hf A hA (by
      rintro v _ ⟨u,i,j,rfl⟩
      rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow]
      exact fin v u i j) (by
      rintro v _ ⟨u,i,j,rfl⟩
      rw [haeq]
      exact arch v u i j)
  have dy : Real.logb 2 ((↑(2^B : ℕ)) : ℝ) = B := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have fac : Real.logb 2 ((↑(T.factorial^c : ℕ)) : ℝ) = c * Real.logb 2 T.factorial := by
    rw [Nat.cast_pow, Real.logb_pow]
  rw [dy,fac] at both
  refine ⟨C,blocks,eq,hr,htot,both.1,fun v u i j => both.2 v _ ⟨u,i,j,rfl⟩,?_⟩
  intro s x
  exact (commonRightFactor_specialize (fun u => sumGrid idx (raw u)) C s x).trans htot

#print axioms u8IntegerCost
#print axioms u8NormalizedCommonCost
end
end Q484.Local
