import Q484.HeightFull.ChosenOrbitPrecision
import Q484.HeightFull.ChosenOrbitSigma
import Q484.HeightFull.IntegralGridOrbit
import Q484.Smooth.Principal

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.Readout Q484.Tensor Q484.Smooth NumberField
open scoped Classical

theorem orbitIdeal {I J X Y F Z : Type} [Field F] [NumberField F]
    (r bits : ℕ) (w : Z → ℕ → F) (corr : Z → Matrix X X F)
    (out : Matrix Y X F) (input : Matrix X Y F)
    (hw : ∀ t j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (w t j))
    (hc : ∀ t i j, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2) (corr t i j))
    (ho : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (out i j))
    (hi : ∀ i j, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)}) (input i j)) :
    let E := (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)})^2
    let left : Word I J r → Matrix Y X F := fun b => if b = (fun _ => .scalar) then out else 0
    E ≠ ⊥ ∧ normalizedLogNorm E / Real.log 2 = 2*(bits:ℝ) ∧
    (∀ t j, IdealClears E (w t j)) ∧
    (∀ t i j, IdealClears E (corr t i j)) ∧
    (∀ b i j, IdealClears E (left b i j)) ∧
    (∀ i j, IdealClears E (input i j)) := by
  intro E left
  have hsub : E ≤ Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)} := by
    unfold E
    rw [pow_two]
    exact Ideal.mul_le_left
  refine ⟨pow_ne_zero 2 (natCast_span_ne_bot (by positivity)), ?_,
    fun t j => (hw t j).restrict hsub, hc, ?_, fun i j => (hi i j).restrict hsub⟩
  · unfold E
    rw [normalizedLogNorm, map_pow, Nat.cast_pow, Real.log_pow,
      Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, Nat.cast_pow,
      Real.log_pow, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    have h : (Module.finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    field_simp
  · intro b i j
    unfold left
    split
    · exact (ho i j).restrict hsub
    · exact fun _ _ => ⟨0, by simp⟩

#print axioms orbitIdeal
end Q484.Signed.Direct
