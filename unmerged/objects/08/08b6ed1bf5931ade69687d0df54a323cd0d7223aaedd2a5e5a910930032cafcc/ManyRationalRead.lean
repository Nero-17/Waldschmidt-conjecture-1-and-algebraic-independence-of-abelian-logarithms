import Q484.CrystalFull.ManyRead
import Q484.Readout.Functional

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Readout MvPolynomial
noncomputable section
variable {σ : Type}

def rationalOnWords {h : ℕ} (L : Form σ h) : Prop :=
  ∀ x : Words σ h → ℚ, ∃ c : ℚ, L (fun w => (x w : ℂ)) = (c : ℂ)

theorem rationalOnWords.add {h : ℕ} {L M : Form σ h}
    (hl : rationalOnWords L) (hm : rationalOnWords M) : rationalOnWords (L+M) := by
  intro x
  obtain ⟨c,hc⟩ := hl x
  obtain ⟨d,hd⟩ := hm x
  exact ⟨c+d,by rw [LinearMap.add_apply,hc,hd,Rat.cast_add]⟩

theorem rationalOnWords.sub {h : ℕ} {L M : Form σ h}
    (hl : rationalOnWords L) (hm : rationalOnWords M) : rationalOnWords (L-M) := by
  intro x
  obtain ⟨c,hc⟩ := hl x
  obtain ⟨d,hd⟩ := hm x
  exact ⟨c-d,by rw [LinearMap.sub_apply,hc,hd,Rat.cast_sub]⟩

theorem rationalOnWords.pair {h : ℕ} {L : Form σ h} (hl : rationalOnWords L)
    (u v : Letter σ) : rationalOnWords (addPair u v L) :=
  fun x => hl (fun w => x (Fin.cons u (Fin.cons v w)))

theorem rationalOnWords.minor {h : ℕ} {L : Form σ h} (hl : rationalOnWords L)
    (s : Option σ) (i j : Fin 2) : rationalOnWords (pairMinor s i j L) := by
  unfold pairMinor
  split <;> exact (hl.pair _ _).sub (hl.pair _ _)

theorem rationalOnWords.coefficients [Fintype σ] [DecidableEq σ] {h : ℕ} {L : Form σ h}
    (hl : rationalOnWords L) : ∃ c : Words σ h → ℚ, L = rationalFunctional ℂ c := by
  classical
  have hx (w : Words σ h) : ∃ c : ℚ, L (Pi.single w 1) = (c : ℂ) := by
    obtain ⟨c,hc⟩ := hl (Pi.single w 1)
    refine ⟨c,?_⟩
    rw [← hc]
    apply congrArg L
    funext i
    by_cases hi : i = w <;> simp [Pi.single_apply,hi]
  choose c hc using hx
  refine ⟨c,?_⟩
  apply LinearMap.ext
  intro x
  have he : x = ∑ w, x w • (Pi.single w 1 : Words σ h → ℂ) := by
    funext v
    simp [Finset.sum_apply,Pi.single_apply]
  change L x = ∑ w, (c w : ℂ) * x w
  conv_lhs => rw [he]
  rw [map_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [map_smul,hc,smul_eq_mul,mul_comm]

theorem many_readout_rat_aux (p : MvPolynomial (Empty ⊕ Slots σ) ℚ) :
    ∃ n : ℕ, ∀ h ≥ n, ∃ L : Form σ h, rationalOnWords L ∧ ∀ (F : Frame ℂ) (A : σ → Frame ℂ),
      F.det ≠ 0 → L (pairColumn h F A) =
        F.det ^ h * aeval (manyEntries Empty.elim (fun i => F⁻¹ * A i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,?_⟩
    rintro h -
    induction h with
    | zero =>
      refine ⟨(algebraMap ℚ ℂ c) • LinearMap.proj (fun i => Fin.elim0 i), ?_, ?_⟩
      · intro x
        exact ⟨c * x (fun i => Fin.elim0 i),by simp⟩
      intros
      simp [pairColumn]
    | succ h ih =>
      obtain ⟨L,hl,hL⟩ := ih
      refine ⟨pairMinor none 0 0 L,hl.minor _ _ _,fun F A hf => ?_⟩
      rw [pairMinor_apply, hL F A hf]
      change (F.adjugate * F) 0 0 * _ = _
      rw [Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, pow_succ]
      ring
  | add p q hp hq =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨n,hn⟩ := hq
    refine ⟨max m n,fun h hh => ?_⟩
    obtain ⟨L,hl,hL⟩ := hm h (le_trans (le_max_left _ _) hh)
    obtain ⟨M,hmrat,hM⟩ := hn h (le_trans (le_max_right _ _) hh)
    refine ⟨L+M,hl.add hmrat,fun F A hf => ?_⟩
    rw [LinearMap.add_apply,hL F A hf,hM F A hf,map_add,mul_add]
  | mul_X p x hp =>
    obtain ⟨n,hn⟩ := hp
    rcases x with x | ⟨s,i,j⟩
    · exact x.elim
    refine ⟨n+1,fun h hh => ?_⟩
    cases h with
    | zero => omega
    | succ h =>
      obtain ⟨L,hl,hL⟩ := hn h (Nat.le_of_succ_le_succ hh)
      refine ⟨pairMinor (some s) i j L,hl.minor _ _ _,fun F A hf => ?_⟩
      have he : F.adjugate = F.det • F⁻¹ := by
        calc
          _ = F.adjugate * (F * F⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hf),mul_one]
          _ = _ := by rw [← mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,one_mul]
      rw [pairMinor_apply,hL F A hf,he,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,
        pow_succ,map_mul,aeval_X]
      simp only [manyEntries,Sum.elim_inr,Option.elim_some]
      ring

theorem many_rational_readout [Fintype σ] [DecidableEq σ] (p : MvPolynomial (Empty ⊕ Slots σ) ℚ) :
    ∃ n : ℕ, ∀ h ≥ n, ∃ c : Words σ h → ℚ, ∀ (F : Frame ℂ) (A : σ → Frame ℂ),
      F.det ≠ 0 → rationalFunctional ℂ c (pairColumn h F A) =
        F.det ^ h * aeval (manyEntries Empty.elim (fun i => F⁻¹ * A i)) p := by
  obtain ⟨n,hn⟩ := many_readout_rat_aux p
  refine ⟨n,fun h hh => ?_⟩
  obtain ⟨L,hl,hL⟩ := hn h hh
  obtain ⟨c,rfl⟩ := hl.coefficients
  exact ⟨c,hL⟩

end
end Q484.JointCrystal
