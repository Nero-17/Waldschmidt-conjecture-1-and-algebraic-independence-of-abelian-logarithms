import U29FixedUntruncatedError
import Q484.Tensor.PhysicalLossBudget
import Q484.Spectral.SampleTraceRound

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Spectral Polynomial
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private theorem u29_two_losses (a b : ℝ) (gap : b + 1 ≤ a) :
    (2:ℝ)^(-a) + (2:ℝ)^(-a) ≤ (2:ℝ)^(-b) := by
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show 1 + -a ≤ -b by linarith only [gap])
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one, two_mul] at h
  exact h

private theorem u29_loss_scalar (P Q b n t k r : ℕ) (mass : ℝ)
    (gap : Q < P) (hc : n ≤ 2^t) (growth : P + 2*t + k + r*t + 3 ≤ b/4)
    (hm : mass ≤ (2:ℝ)^(-(P:ℝ)-2)) :
    (2:ℝ)^(-(P:ℝ)) +
      ((2:ℝ)^(-((b/4 : ℕ):ℝ)+t+k+((t:ℝ)+r*t)) + (n:ℝ)*(1/2^b)*((2:ℝ)^r)^t) +
      mass ≤ (2:ℝ)^(-(Q:ℝ)) := by
  have loss := physicalLoss (P := P) (W := r) (L := t) (k := k) (t := t)
    (b := b) (B := (2:ℝ)^r) (lossExp := (k:ℝ)) (prec := ((b/4 : ℕ):ℝ))
    (pow_nonneg (by norm_num) r) le_rfl hc le_rfl (Nat.cast_le.mpr growth)
    (growth.trans (Nat.div_le_self b 4)) hm
  have h : (Q:ℝ) + 1 ≤ (P:ℝ) := by
    rw [← Nat.cast_succ]
    exact Nat.cast_le.mpr gap
  rw [add_assoc]
  exact (add_le_add le_rfl loss).trans (u29_two_losses _ _ h)

private theorem u29_loss_stage (U b n t k r : ℕ) (mass : ℝ)
    (hu : 2 ≤ U) (ht : t = U^100) (hc : n ≤ 2^(U^2))
    (growth : U^380 + 2*t + k + r*t + 3 ≤ b/4)
    (hm : mass ≤ (2:ℝ)^(-((U:ℝ)^380)-2)) :
    (2:ℝ)^(-((U:ℝ)^380)) +
      ((2:ℝ)^(-((b/4 : ℕ):ℝ)+t+k+((t:ℝ)+r*t)) + (n:ℝ)*(1/2^b)*((2:ℝ)^r)^t) +
      mass ≤ (2:ℝ)^(-((U:ℝ)^350)) := by
  have gap : U^350 < U^380 := pow_lt_pow_right₀ (show 1 < U from hu) (by decide)
  have hpow : U^2 ≤ t := by
    rw [ht]
    exact Nat.pow_le_pow_right (show 0 < U from lt_trans Nat.zero_lt_one hu) (by decide)
  have hn : n ≤ 2^t := hc.trans (Nat.pow_le_pow_right (by decide) hpow)
  have cast : mass ≤ (2:ℝ)^(-((U^380 : ℕ):ℝ)-2) := by
    rw [Nat.cast_pow]
    exact hm
  have h := u29_loss_scalar (U^380) (U^350) b n t k r mass gap hn growth cast
  rw [Nat.cast_pow, Nat.cast_pow] at h
  exact h

private theorem u29_loss_array {J I : Type} [Fintype J] [Fintype I] (e : J ≃ I)
    (ref G Zpre : J → ℝ) (supp : I → Finset ℤ) (coeffs : I → ℤ → ℤ)
    (m : ℕ) (δ η goal tail : ℝ)
    (ht : ‖realToArray ref - realToArray G - realToArray Zpre‖ ≤ δ)
    (hl : frob (Zpre - (fun j => ∑ i ∈ supp (e j),
      (coeffs (e j) i : ℝ) * (2:ℝ)^i)) ≤ η)
    (hm : Real.sqrt ((∑ x, (∑ i ∈ supp x, |(coeffs x i : ℝ)|)^2) /
      ((2:ℝ)^(m+1))^2) ≤ tail)
    (budget : ∀ mass : ℝ, mass ≤ tail → δ + η + mass ≤ goal) :
    ‖realToArray Zpre - realToArray (fun j => ∑ i ∈ supp (e j),
      (coeffs (e j) i : ℝ) * (2:ℝ)^i)‖ ≤ η ∧
    δ + η + Real.sqrt ((∑ j, (∑ i ∈ supp (e j), |(coeffs (e j) i : ℝ)|)^2) /
      ((2:ℝ)^(m+1))^2) ≤ goal ∧
    frob (ref - (fun j => dyadicTrunc (supp (e j)) (coeffs (e j)) m) - G) ≤ goal ∧
    ∀ j, ∃ z : ℤ, dyadicTrunc (supp (e j)) (coeffs (e j)) m = (z:ℝ) / 2^m := by
  let mass := fun x => (∑ i ∈ supp x, |(coeffs x i : ℝ)|)^2
  have hmass : Real.sqrt ((∑ j, mass (e j)) / ((2:ℝ)^(m+1))^2) ≤ tail := by
    rw [Equiv.sum_comp e mass]
    exact hm
  have total := budget _ hmass
  rw [← realToArray_norm, realToArray_sub] at hl
  exact ⟨hl, total, (complex_to_dyadic_error ref G (realToArray Zpre) (supp ∘ e)
    (coeffs ∘ e) m δ η ht hl).trans total, fun j => dyadicTrunc_denominator _ _ _⟩

/-- The same polynomial and full Gaussian support enter the trace bound,
the mass sum, and the single truncation on the station streams. -/
theorem u29_fixed_final_loss {Ω : Type} [Fintype Ω] (U s d k r m : ℕ)
    (hu : 2 ≤ U) (hc : Fintype.card Ω ≤ 2^(U^2)) :
    let b : ℕ := 2^U
    let t := U^100
    let N := t*(b+s*(b+b)+b)+b
    let prec : ℝ := ((b/4 : ℕ) : ℝ)
    U^380+2*t+k+r*t+3 ≤ b/4 →
    ∀ (p : ChainEntries s d t → GaussianInt[X]) (G Zpre : StationStreams s d t → ℝ),
    let e := streamEntries s d t
    let ref := identityPower s d t ∘ e
    let supp := fun x => gaussianSupport N (p x)
    let coeffs := fun x => gaussianRealCoeff N (p x)
    let δ := (2:ℝ)^(-((U:ℝ)^380))
    let η := (2:ℝ)^(-prec+t+k+((t:ℝ)+r*t)) + (Fintype.card Ω:ℝ)*(1/2^b)*((2:ℝ)^r)^t
    let mass := fun x => (∑ i ∈ supp x, |(coeffs x i : ℝ)|)^2
    let Zfinal := fun j => dyadicTrunc (supp (e j)) (coeffs (e j)) m
    ‖realToArray ref - realToArray G - realToArray Zpre‖ ≤ δ →
    frob (Zpre - u29Full N (p ∘ e)) ≤ η →
    Real.sqrt ((∑ x, mass x) / ((2:ℝ)^(m+1))^2) ≤ (2:ℝ)^(-((U:ℝ)^380)-2) →
    ‖realToArray Zpre - realToArray (fun j => ∑ i ∈ supp (e j),
      (coeffs (e j) i : ℝ) * (2:ℝ)^i)‖ ≤ η ∧
    δ + η + Real.sqrt ((∑ j, mass (e j)) / ((2:ℝ)^(m+1))^2) ≤ (2:ℝ)^(-((U:ℝ)^350)) ∧
    frob (ref - Zfinal - G) ≤ (2:ℝ)^(-((U:ℝ)^350)) ∧
    ∀ j, ∃ z : ℤ, Zfinal j = (z:ℝ) / 2^m := by
  intro b t N prec growth p G Zpre e ref supp coeffs δ η mass Zfinal ht hl tail
  exact u29_loss_array e ref G Zpre supp coeffs m δ η ((2:ℝ)^(-((U:ℝ)^350)))
    ((2:ℝ)^(-((U:ℝ)^380)-2)) ht hl tail
    (fun a ha => u29_loss_stage U b (Fintype.card Ω) t k r a hu rfl hc growth ha)

#print axioms u29_fixed_final_loss
end Q484.Unnumbered20
