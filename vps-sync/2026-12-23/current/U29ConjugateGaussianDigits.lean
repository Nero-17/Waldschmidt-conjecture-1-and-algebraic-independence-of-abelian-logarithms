import Q484.Spectral.GaussianDigits

namespace Q484.Spectral
open Polynomial
noncomputable section
namespace PairedDigits

def half (a : ℤ) : ℤ := if 0 ≤ a then a/2 else -((-a)/2)

theorem half_neg (a : ℤ) : half (-a) = -half a := by
  unfold half
  split_ifs <;> omega

theorem step (a : ℤ) (n : ℕ) (ha : |a| < 2^(n+1)) :
    |half a| < 2^n ∧ |a-2*half a| ≤ 1 := by
  rw [pow_succ,abs_lt] at ha
  rw [abs_lt,abs_le]
  unfold half
  split <;> omega

def digits : ℕ → ℤ → ℤ → GaussianInt[X]
  | 0, _, _ => 0
  | n+1, a, c =>
    C (⟨a-2*half a,c-2*half c⟩ : GaussianInt) + digits n (half a) (half c) * X

theorem digits_zero (n : ℕ) : digits n 0 0 = 0 := by
  have h : half 0 = 0 := by unfold half; norm_num
  have hz : (⟨0,0⟩ : GaussianInt) = 0 := rfl
  induction n with
  | zero => rfl
  | succ n ih => rw [digits,h,ih]; simp [hz]

theorem digits_star (n : ℕ) (a c : ℤ) (i : ℕ) :
    (digits n a (-c)).coeff i = star ((digits n a c).coeff i) := by
  induction n generalizing a c i with
  | zero => simp [digits]
  | succ n ih =>
    simp only [digits,half_neg]
    cases i with
    | zero =>
      rw [coeff_add,coeff_add,coeff_C_zero,coeff_C_zero,coeff_mul_X_zero,
        coeff_mul_X_zero,add_zero,add_zero]
      apply Zsqrtd.ext
      · rfl
      · change -c - 2 * -half c = -(c - 2 * half c)
        ring
    | succ i => simpa [coeff_mul_X] using ih (half a) (half c) i

theorem digits_spec (n : ℕ) (a c : ℤ) (ha : |a| < 2^n) (hc : |c| < 2^n) :
    eval₂RingHom gaussianPlus (2 : ℂ) (digits n a c) = (a : ℂ) + c * Complex.I ∧
    (∀ i ≥ n, (digits n a c).coeff i = 0) ∧
    ∀ i, |((digits n a c).coeff i).re| ≤ 1 ∧ |((digits n a c).coeff i).im| ≤ 1 := by
  induction n generalizing a c with
  | zero =>
    rw [pow_zero,abs_lt] at ha hc
    have h : a = 0 := by omega
    have t : c = 0 := by omega
    refine ⟨by simp [digits,h,t],by simp [digits],?_⟩
    intro i
    rw [digits,coeff_zero]
    change |(0 : ℤ)| ≤ 1 ∧ |(0 : ℤ)| ≤ 1
    norm_num
  | succ n ih =>
    obtain ⟨hu,hr⟩ := step a n ha
    obtain ⟨hv,hs⟩ := step c n hc
    obtain ⟨he,ht,hd⟩ := ih (half a) (half c) hu hv
    let t : GaussianInt := ⟨a-2*half a,c-2*half c⟩
    rw [digits]
    refine ⟨?_,?_,?_⟩
    · have hC : eval₂RingHom gaussianPlus (2 : ℂ) (C t) = gaussianPlus t := eval₂_C _ _
      have hX : eval₂RingHom gaussianPlus (2 : ℂ) X = 2 := eval₂_X _ _
      rw [map_add,map_mul,hC,hX,he]
      change (((a-2*half a : ℤ) : ℂ) + ((c-2*half c : ℤ) : ℂ) * Complex.I) + _ = _
      push_cast
      ring
    · rintro (_|i) hi
      · omega
      · simp [coeff_mul_X,ht i (by omega)]
    · rintro (_|i)
      · simpa using (show |t.re| ≤ 1 ∧ |t.im| ≤ 1 from ⟨hr,hs⟩)
      · simpa [coeff_mul_X] using hd i

def nearest (x : ℝ) : ℤ := if 0 ≤ x then ⌊x+1/2⌋ else -⌊-x+1/2⌋

theorem nearest_zero : nearest 0 = 0 := by
  unfold nearest
  rw [if_pos le_rfl]
  exact (Int.floor_eq_iff.mpr (by norm_num))

theorem nearest_neg (x : ℝ) : nearest (-x) = -nearest x := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [nearest,nearest,if_pos (by linarith),if_neg (by linarith),neg_neg]
  · simp [h,nearest_zero]
  · rw [nearest,nearest,if_neg (by linarith),if_pos (by linarith),neg_neg]

theorem nearest_error (x : ℝ) : |x - (nearest x : ℝ)| ≤ 1/2 := by
  have pos (y : ℝ) : |y - (⌊y+1/2⌋ : ℝ)| ≤ 1/2 := by
    have hl := Int.floor_le (y + 1/2)
    have hu := Int.lt_floor_add_one (y + 1/2)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  unfold nearest
  split
  · exact pos x
  · rw [Int.cast_neg,← abs_neg,show -(x - -(⌊-x+1/2⌋ : ℝ)) = -x - (⌊-x+1/2⌋ : ℝ) by ring]
    exact pos (-x)

theorem coordinate (x : ℝ) (b k : ℕ) (hx : |x| ≤ 2^k) :
    |nearest (x * 2^b)| < 2^(b+k+1) := by
  let a := nearest (x * 2^b)
  have he : |x * 2^b - (a : ℝ)| ≤ 1/2 := nearest_error _
  have h : |x * 2^b| ≤ 2^(b+k) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2^b), pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have h1 : (1 : ℝ) ≤ 2^(b+k) := one_le_pow₀ (by norm_num)
  have h2 : |(a : ℝ)| < 2^(b+k+1) := by
    rw [pow_succ, abs_lt]
    rw [abs_le] at he h
    constructor <;> linarith
  have ha : |a| < (2 : ℤ)^(b+k+1) := by exact_mod_cast h2
  exact ha

def rounded (b k : ℕ) (z : ℂ) : GaussianInt[X] :=
  digits (b+k+1) (nearest (z.re * 2^b)) (nearest (z.im * 2^b))

theorem rounded_star (b k : ℕ) (z : ℂ) (i : ℕ) :
    (rounded b k (star z)).coeff i = star ((rounded b k z).coeff i) := by
  have hr : (star z).re = z.re := rfl
  have hi : (star z).im = -z.im := rfl
  unfold rounded
  rw [hr,hi,neg_mul,nearest_neg,digits_star]

end PairedDigits
open PairedDigits

theorem u29ConjugateGaussianDigits (b k : ℕ) :
    let D := b+k+1
    ∃ F : ℂ → GaussianInt[X], F 0 = 0 ∧
      (∀ z n, (F (star z)).coeff n = star ((F z).coeff n)) ∧
      (∀ (x : ℝ) n, ((F (x : ℂ)).coeff n).im = 0) ∧
      ∀ z : ℂ, ‖z‖ ≤ 2^k →
        (F z).natDegree ≤ D ∧ gaussianMass (F z) ≤ 2*(D : ℝ) ∧
        (∀ i, |((F z).coeff i).re| ≤ 1 ∧ |((F z).coeff i).im| ≤ 1) ∧
        ‖z - gaussianEval gaussianPlus b 2 (F z)‖ ≤ 1 / 2^b := by
  intro D
  refine ⟨rounded b k,?_,rounded_star b k,?_,?_⟩
  · simp [rounded,nearest_zero,digits_zero]
  · intro x i
    have hs : star (x : ℂ) = (x : ℂ) := by
      change (starRingEnd ℂ) (x : ℂ) = _
      exact Complex.conj_ofReal x
    have h := rounded_star b k (x : ℂ) i
    rw [hs] at h
    have he := congrArg (fun w : GaussianInt => w.im) h
    change ((rounded b k (x : ℂ)).coeff i).im = -((rounded b k (x : ℂ)).coeff i).im at he
    omega
  intro z hz
  let a := nearest (z.re * 2^b)
  let c := nearest (z.im * 2^b)
  have ha : |a| < 2^D := coordinate z.re b k ((Complex.abs_re_le_norm z).trans hz)
  have hc : |c| < 2^D := coordinate z.im b k ((Complex.abs_im_le_norm z).trans hz)
  have ha' : |z.re * 2^b - (a : ℝ)| ≤ 1/2 := nearest_error _
  have hc' : |z.im * 2^b - (c : ℝ)| ≤ 1/2 := nearest_error _
  obtain ⟨hp,hs,hd⟩ := digits_spec D a c ha hc
  obtain ⟨hdeg,hm⟩ := gaussianDigits_mass _ _ hs hd
  refine ⟨hdeg,hm,hd,?_⟩
  change ‖z - gaussianEval gaussianPlus b 2 (digits D a c)‖ ≤ 1 / 2^b
  rw [gaussianEval, hp, zpow_neg, zpow_natCast, inv_mul_eq_div,
    ← mul_div_cancel_right₀ z (pow_ne_zero b (by norm_num : (2 : ℂ) ≠ 0)), ← sub_div, norm_div]
  have h : ‖z * 2^b - ((a : ℂ) + c * Complex.I)‖ ≤ 1 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    have he : (2 : ℂ)^b = ((2^b : ℝ) : ℂ) := by push_cast; rfl
    have hre : ((2 : ℂ)^b).re = 2^b := by rw [he, Complex.ofReal_re]
    have him : ((2 : ℂ)^b).im = 0 := by rw [he, Complex.ofReal_im]
    simp [hre, him]
    linarith
  rw [norm_pow, Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right h (by positivity)

#print axioms u29ConjugateGaussianDigits
end
end Q484.Spectral
