import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

namespace Q484.Height
open PowerSeries
noncomputable section
variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
private theorem prior_prod (D F : PowerSeries K) (n : ℕ)
    (h : ∀ k < n, coeff k D = 0) :
    coeff n (D * F) = coeff n D * constantCoeff F := by
  rw [coeff_mul, Finset.sum_eq_single (n,0)]
  · simp
  · rintro ⟨i,j⟩ hij ne
    have e : i + j = n := Finset.mem_antidiagonal.mp hij
    have lt : i < n := by
      by_contra! hh
      exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    simp [h i lt]
  · simp

omit [CharZero K] in
private theorem prior_scaled (D : PowerSeries K) (n : ℕ) :
    coeff n (X * derivative D - 2 * D) = ((n : K) - 2) * coeff n D := by
  rw [map_sub, two_mul, map_add]
  cases n with
  | zero => simp; ring
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem normalizedX_descend {L : Type} [Field L] [CharZero L] (f : K →+* L)
    (g₂ g₃ : K) (A : PowerSeries L) (a : constantCoeff A = 1)
    (hA : (X * derivative A - 2 * A)^2 =
      4 * A^3 - C (f g₂) * X^4 * A - C (f g₃) * X^6) :
    ∃ B : PowerSeries K, PowerSeries.map f B = A := by
  classical
  have every (n : ℕ) : ∃ c : K, f c = coeff n A := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n = 0
      · exact ⟨1, by rw [hn,coeff_zero_eq_constantCoeff,a,map_one]⟩
      let P : PowerSeries K := PowerSeries.mk fun k => if hk : k < n then
        (ih k hk).choose else 0
      let B := PowerSeries.map f P
      let D := A - B
      have prior : ∀ k < n, coeff k D = 0 := by
        intro k hk
        rw [show D = A - B from rfl, map_sub, sub_eq_zero]
        unfold B P
        rw [coeff_map,coeff_mk,dite_eq_left hk]
        exact (ih k hk).choose_spec.symm
      have b : constantCoeff B = 1 := by
        have e := prior 0 (Nat.pos_of_ne_zero hn)
        rw [show D = A - B from rfl,coeff_zero_eq_constantCoeff,map_sub,a,sub_eq_zero] at e
        exact e.symm
      let R := (X * derivative P - 2 * P)^2 -
        (4 * P^3 - C g₂ * X^4 * P - C g₃ * X^6)
      let F := (X * derivative A - 2 * A) + (X * derivative B - 2 * B)
      let G := 4 * (A^2 + A*B + B^2) - C (f g₂) * X^4
      have hd : PowerSeries.map f (derivative P) = derivative B := by
        ext i
        simp only [B,coeff_map,coeff_derivative,map_mul,map_add,map_one,map_natCast]
      have eq : (X * derivative D - 2 * D) * F = D * G - PowerSeries.map f R := by
        unfold D F G R
        rw [map_sub]
        simp only [map_sub,map_mul,map_pow,map_ofNat,PowerSeries.map_X,PowerSeries.map_C,hd]
        unfold B
        linear_combination hA
      have cF : constantCoeff F = -4 := by simp only [F,map_add,map_mul,map_sub,constantCoeff_X,zero_mul,map_ofNat,a,b] <;> ring
      have cG : constantCoeff G = 12 := by simp only [G,map_add,map_mul,map_pow,map_sub,constantCoeff_X,map_ofNat,a,b] <;> ring
      have he := congrArg (coeff n) eq
      rw [prior_prod _ F n (fun k hk => by rw [prior_scaled,prior k hk,mul_zero]),
        prior_scaled,map_sub (coeff n) (D * G) (PowerSeries.map f R),prior_prod D G n prior,cF,cG,coeff_map] at he
      have ez : coeff n B = 0 := by
        unfold B P
        rw [coeff_map,coeff_mk,dite_eq_right (lt_irrefl n),map_zero]
      have eD : coeff n D = coeff n A := by unfold D; rw [map_sub,ez,sub_zero]
      rw [eD] at he
      refine ⟨coeff n R / (4 * ((n:K)+1)), ?_⟩
      rw [map_div₀,map_mul,map_ofNat,map_add,map_natCast,map_one,div_eq_iff
        (mul_ne_zero (by norm_num) (by exact_mod_cast Nat.succ_ne_zero n))]
      linear_combination he
  choose c hc using every
  refine ⟨PowerSeries.mk c, ?_⟩
  ext n
  rw [coeff_map,coeff_mk,hc]
#print axioms normalizedX_descend
end
end Q484.Height

