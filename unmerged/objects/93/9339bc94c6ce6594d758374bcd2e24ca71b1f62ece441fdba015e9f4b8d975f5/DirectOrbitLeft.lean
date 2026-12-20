import Q484.HeightFull.ChosenOrbitSigma
import Q484.HeightFull.ChosenRationalLocal

namespace Q484.HeightGrid.Direct
open Q484.Crystal Q484.Division Q484.Smooth NumberField IsDedekindDomain
open scoped Classical
set_option maxHeartbeats 2800000

theorem orbitLeft {I J X Y F Base : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F]
    [Fintype (Col I J)] [DecidableEq (Col I J)] [Fintype X]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (r len : ℕ) (out : Matrix Y X F) (input : Matrix X Y F)
    {u M bits : ℕ} {W archM localM : ℝ}
    (hM : (M:ℝ) ≤ W) (hu : (u:ℝ)+2 ≤ W) (hb : (bits:ℝ) ≤ 10*W)
    (hx : Fintype.card X ≤ 2^u) (ha : 0 ≤ archM) (hl : 0 ≤ localM)
    (ho : ∀ τ : F →+* ℂ, ∀ i k, ‖τ (out i k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits)
    (hi : ∀ τ : F →+* ℂ, ∀ i k, ‖τ (input i k)‖ ≤ 2^M + 2 / (2 : ℝ)^bits)
    (hd : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i j)) :
    let left : Word I J r → Matrix Y X F := fun b => if b = (fun _ => .scalar) then out else 0
    (∀ (σ : F →ₐ[ℚ] ℂ) i, (∑ q, ∑ x, ‖σ (left q i x)‖) ≤ (2:ℝ)^(20*W)*((2:ℝ)^archM)^(len+1)) ∧
    (∀ (σ : F →ₐ[ℚ] ℂ) x k, ‖σ (input x k)‖ ≤ (2:ℝ)^(20*W)*((2:ℝ)^archM)^(len+1)) ∧
    (∀ v letter i j, ‖algebraMap F (receiveField F p place v) (left letter i j)‖ ≤
      (2:ℝ)^(20*W)*((2:ℝ)^localM)^(len+1)) := by
  intro left
  have hW : 0 ≤ W := (Nat.cast_nonneg _).trans hM
  have mono (a : ℝ) (h : 0 ≤ a) : (2:ℝ)^(20*W) ≤ (2:ℝ)^(20*W)*((2:ℝ)^a)^(len+1) :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Real.one_le_rpow (by norm_num) h))
  have bound : (2:ℝ)^M + 2 / (2:ℝ)^bits ≤ (2:ℝ)^(M+2) := by
    have h := div_le_self (by norm_num : (0:ℝ) ≤ 2) (one_le_pow₀ (n:=bits) (by norm_num : (1:ℝ) ≤ 2))
    rw [pow_add]
    linarith [one_le_pow₀ (n:=M) (by norm_num : (1:ℝ) ≤ 2)]
  refine ⟨?_,?_,?_⟩
  · intro σ i
    rw [Finset.sum_eq_single (fun _ => Col.scalar)]
    · simp only [left, if_true]
      refine (Finset.sum_le_sum (fun x _ => (ho σ.toRingHom i x).trans bound)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine le_trans (mul_le_mul_of_nonneg_right (show (Fintype.card X:ℝ) ≤ (2:ℝ)^u by exact_mod_cast hx)
        (by positivity)) (le_trans ?_ (mono archM ha))
      rw [← pow_add, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith
    · intro b _ h
      simp [left,h]
    · simp
  · intro σ x k
    refine ((hi σ.toRingHom x k).trans bound).trans (le_trans ?_ (mono archM ha))
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) u]
  · intro v b i j
    refine le_trans ?_ (mono localM hl)
    unfold left
    split
    · have hd' : IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^1) (out i j) := by
        simpa using hd i j
      apply (receive_dyadic p place v hd').trans
      split
      · rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        linarith
      · rw [one_pow]
        exact Real.one_le_rpow (by norm_num) (by positivity)
    · simp only [Matrix.zero_apply,map_zero,norm_zero]
      positivity

#print axioms orbitLeft
end Q484.HeightGrid.Direct
