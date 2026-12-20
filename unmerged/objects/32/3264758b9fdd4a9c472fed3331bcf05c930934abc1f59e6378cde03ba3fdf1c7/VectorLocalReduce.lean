import Mathlib

namespace Q484.HeightFull
open MvPolynomial
set_option maxHeartbeats 1400000

/-- The only pole order missing from the affine Weierstrass ring is one. -/
theorem vectorLocalReduce {K F : Type} [Field K] [Field F] [Algebra K F]
    (R : Subalgebra K F) (s x y : F) (hs : s ≠ 0)
    (hsR : s ∈ R)
    (res : ∀ r ∈ R, ∃ a : K, ∃ b ∈ R, r = algebraMap K F a + s * b)
    (hx : ∃ b ∈ R, s^2 * x = 1 + s*b)
    (hy : ∃ b ∈ R, s^3 * y = 1 + s*b)
    (n : ℕ) (f : F) (hf : s^n * f ∈ R) :
    ∃ (p : MvPolynomial (Fin 2) K) (c : K),
      f - aeval ![x,y] p - algebraMap K F c / s ∈ R := by
  have mono (m : ℕ) : ∃ p : MvPolynomial (Fin 2) K, ∃ b ∈ R,
      s^(m+2) * aeval ![x,y] p = 1 + s*b := by
    induction m using Nat.twoStepInduction with
    | zero => exact ⟨X 0,by simpa using hx⟩
    | one => exact ⟨X 1,by simpa using hy⟩
    | more m h _ =>
      obtain ⟨p,b,hb,eb⟩ := h
      obtain ⟨a,ha,ea⟩ := hx
      refine ⟨p * X 0, b+a+s*b*a,
        R.add_mem (R.add_mem hb ha) (R.mul_mem (R.mul_mem hsR hb) ha),?_⟩
      rw [pow_add,map_mul,aeval_X]
      change s^(m+2)*s^2*(aeval ![x,y] p * x) = _
      rw [mul_mul_mul_comm,eb,ea]
      ring
  induction n generalizing f with
  | zero => exact ⟨0,0,by simpa using hf⟩
  | succ n ih =>
    obtain ⟨a,b,hb,eb⟩ := res _ hf
    cases n with
    | zero =>
      refine ⟨0,a,?_⟩
      simp only [map_zero,sub_zero]
      convert hb using 1
      rw [sub_eq_iff_eq_add]
      field_simp
      linear_combination eb
    | succ m =>
      obtain ⟨q,d,hd,ed⟩ := mono m
      let g := f - algebraMap K F a * aeval ![x,y] q
      have hg : s^(m+1) * g ∈ R := by
        have e : s^(m+1) * g = b - algebraMap K F a * d := by
          apply mul_left_cancel₀ hs
          unfold g
          linear_combination eb - (algebraMap K F a) * ed
        rw [e]
        exact R.sub_mem hb (R.mul_mem (R.algebraMap_mem _) hd)
      obtain ⟨p,c,hp⟩ := ih g hg
      refine ⟨C a * q + p,c,?_⟩
      rw [map_add,map_mul,aeval_C,← sub_sub]
      exact hp

#print axioms vectorLocalReduce
end Q484.HeightFull
