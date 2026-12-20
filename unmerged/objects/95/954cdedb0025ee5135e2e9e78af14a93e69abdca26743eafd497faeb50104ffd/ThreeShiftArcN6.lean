import Mathlib
namespace Q484.MixedSlots
open Finset
open scoped Classical
noncomputable def arcTickN6 (N q : ℕ) (j : Fin q) : ℤ := ⌊(j.val : ℝ)*N/q⌋

theorem threeShiftArcN6 {N q : ℕ} (hq : 0 < q) (hN : q ≤ N)
    (shift center radius : ℝ) (width : (2*radius+1)*q ≤ (N : ℝ)) :
    (univ.filter fun j : Fin q => ∃ k : ℤ,
      |shift + (arcTickN6 N q j : ℝ) + k*N - center| ≤ radius).card ≤ 1 := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hn' : (0:ℝ) < N := by exact_mod_cast hq.trans_le hN
  have bounds (j : Fin q) (k : ℤ)
      (h : |shift + (arcTickN6 N q j : ℝ) + k*N - center| ≤ radius) :
      (center-shift-radius)*q ≤ ((j.val : ℤ) + k*q : ℤ) * (N:ℝ) ∧
      (((j.val : ℤ) + k*q : ℤ) : ℝ) * N < (center-shift+radius+1)*q := by
    have lo := (le_div_iff₀ hq').mp (Int.floor_le ((j.val:ℝ)*N/q))
    have hi := (div_lt_iff₀ hq').mp (Int.lt_floor_add_one ((j.val:ℝ)*N/q))
    rcases abs_le.mp h with ⟨a,b⟩
    unfold arcTickN6 at a b
    push_cast
    constructor
    · linarith only [lo,mul_le_mul_of_nonneg_right a hq'.le]
    · linarith only [hi,mul_le_mul_of_nonneg_right b hq'.le]
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨k,hk⟩ := (mem_filter.mp hi).2
  obtain ⟨l,hl⟩ := (mem_filter.mp hj).2
  obtain ⟨a,b⟩ := bounds i k hk
  obtain ⟨c,d⟩ := bounds j l hl
  have eq : (i.val:ℤ) + k*q = (j.val:ℤ) + l*q := by
    rcases lt_trichotomy ((i.val:ℤ)+k*q) ((j.val:ℤ)+l*q) with h|h|h
    · have e : (((i.val:ℤ)+k*q:ℤ):ℝ)+1 ≤ (((j.val:ℤ)+l*q:ℤ):ℝ) := by exact_mod_cast Int.add_one_le_of_lt h
      linarith only [a,d,width,mul_le_mul_of_nonneg_right e hn'.le]
    · exact h
    · have e : (((j.val:ℤ)+l*q:ℤ):ℝ)+1 ≤ (((i.val:ℤ)+k*q:ℤ):ℝ) := by exact_mod_cast Int.add_one_le_of_lt h
      linarith only [c,b,width,mul_le_mul_of_nonneg_right e hn'.le]
  have em := congrArg (fun x : ℤ => x % q) eq
  simp only [Int.add_mul_emod_self_right,Int.emod_eq_of_lt (Int.natCast_nonneg i.val)
    (by exact_mod_cast i.isLt : (i.val:ℤ) < q), Int.emod_eq_of_lt (Int.natCast_nonneg j.val)
    (by exact_mod_cast j.isLt : (j.val:ℤ) < q)] at em
  exact Fin.ext (by exact_mod_cast em)
#print axioms threeShiftArcN6
theorem arcTickInjectiveN6 {N q : ℕ} (hq : 0 < q) (hN : q ≤ N) :
    Function.Injective (fun j : Fin q => (arcTickN6 N q j : ZMod N)) := by
  intro i j h
  have hd : (N : ℤ) ∣ arcTickN6 N q i - arcTickN6 N q j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, sub_eq_zero]
    exact h
  obtain ⟨k,hk⟩ := hd
  have h' := threeShiftArcN6 hq hN 0 (arcTickN6 N q i) 0 (by simpa using (show (q:ℝ) ≤ N by exact_mod_cast hN))
  refine card_le_one.mp h' i (mem_filter.mpr ⟨mem_univ i, 0, by simp⟩)
    j (mem_filter.mpr ⟨mem_univ j,k,?_⟩)
  have he : (arcTickN6 N q i : ℝ) - arcTickN6 N q j = (N:ℝ)*k := by exact_mod_cast hk
  rw [show (0:ℝ) + arcTickN6 N q j + k*N - arcTickN6 N q i = 0 by linarith, abs_zero]
  exact le_rfl

#print axioms arcTickInjectiveN6
end Q484.MixedSlots
