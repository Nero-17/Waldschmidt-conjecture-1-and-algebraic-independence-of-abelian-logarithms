import Q484.MixedFull.MarkedTorusRaw
import Q484.MixedFull.JetProductSeries
import Q484.MixedFull.MarkedTorusPolynomial

namespace Q484.Mixed
open MvPolynomial Q484.HeightGrid
open scoped Classical
noncomputable section

private theorem markedTriangle (K : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ n ∈ Finset.range K, ∑ i ∈ Finset.range (n+1), f i (n-i)) =
    ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range (K-i), f i j := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := fun i =>
      ∑ j ∈ Finset.range (K+1-i), f i j), Finset.sum_range_succ (f := fun i => f i (K-i))]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro i hi
      have := Finset.mem_range.mp hi
      rw [show K+1-i = K-i+1 by omega, Finset.sum_range_succ]
    · simp


theorem markedTaylor_add (x z : ℂ) (cut : ℕ) :
    (∑ h ∈ Finset.range (cut+1), (x+z)^h / (h.factorial : ℂ)) =
      ∑ k ∈ Finset.range (cut+1),
        (∑ h ∈ Finset.range (cut-k+1), x^h / (h.factorial : ℂ)) *
          (z^k / (k.factorial : ℂ)) := by
  rw [add_comm x z]
  refine Eq.trans ?_ ((markedTriangle (cut+1)
    (fun k h => x^h / (h.factorial : ℂ) * (z^k / (k.factorial : ℂ)))).trans ?_)
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have he : (h.choose k : ℂ) * k.factorial * (h-k).factorial = h.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hn : (h.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero h
    have hi : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hj : ((h-k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (h-k)
    field_simp
    rw [← he]
    ring
  · refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.mp hk
    rw [show cut+1-k = cut-k+1 by omega, Finset.sum_mul]

variable {T F I : Type} [Fintype T] [Field F] [Fintype I] {d : ℕ}

def boundedMarkedTorusPolynomial (I : Type) [Fintype I] (j N : ℕ) (ζ : T → Fˣ)
    (a : T → ℤ) (t : Fin d) (k : Fin d → ℕ) (cut : ℕ) :=
  if k t ≤ cut then markedTorusPolynomial I j N ζ a t k cut else 0

theorem boundedMarkedTorusPolynomial_eq (j N : ℕ) (ζ : T → Fˣ)
    (a : T → ℤ) (t : Fin d) (k : Fin d → ℕ) (cut : ℕ) (h : k t ≤ cut) :
    boundedMarkedTorusPolynomial I j N ζ a t k cut =
      markedTorusPolynomial I j N ζ a t k cut := ite_eq_left h

theorem markedAxis_hasSum (t : Fin d) (w : Fin d → ℂ) (cut : ℕ)
    (f : (Fin d → ℕ) → ℂ) (b : ℕ → ℂ)
    (h : ∀ k, f k = if k t ≤ cut ∧ (∀ i, i ≠ t → k i = 0) then b (k t) else 0) :
    HasSum (fun k => f k * ∏ i, w i ^ k i)
      (∑ k ∈ Finset.range (cut+1), b k * w t ^ k) := by
  let e := fun n : ℕ => fun i : Fin d => if i = t then n else 0
  have he (n : ℕ) : e n t = n := by simp [e]
  have hi : Function.Injective e := fun n m hm => by
    simpa only [he] using congrFun hm t
  have hs : HasSum (fun k => f k * ∏ i, w i ^ k i)
      (∑ k ∈ (Finset.range (cut+1)).image e, f k * ∏ i, w i ^ k i) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    rw [h, ite_eq_right, zero_mul]
    rintro ⟨hl, hz⟩
    apply hk
    refine Finset.mem_image.mpr ⟨k t, Finset.mem_range.mpr (by omega), ?_⟩
    funext i
    by_cases hit : i = t
    · subst i
      exact he _
    · simp [e, hit, hz i hit]
  rw [Finset.sum_image hi.injOn] at hs
  convert hs using 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hl := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hz : ∀ i, i ≠ t → e k i = 0 := fun i hit => ite_eq_right hit
  rw [h, ite_eq_left ⟨by rw [he]; exact hl, hz⟩, Finset.prod_eq_single t, he]
  · intro i _ hit
    rw [hz i hit, pow_zero]
  · simp

set_option maxHeartbeats 600000 in
theorem boundedMarkedTorusPolynomial_hasSum (σ : F →+* ℂ) (v : I → ℂ)
    (u : T → ℂ) (j N : ℕ) (ζ : T → Fˣ) (a : T → ℤ) (t : Fin d)
    (w : Fin d → ℂ) (cut : ℕ) :
    HasSum (fun k => eval (Sum.elim v u) (MvPolynomial.map σ
      (boundedMarkedTorusPolynomial I j N ζ a t k cut)) * ∏ i, w i ^ k i)
      ((∏ i, σ (ζ i : F) ^ a i) *
        ∑ h ∈ Finset.range (cut+1),
          ((((j : ℂ) / (N : ℂ)) + w t) * ∑ i, (a i : ℂ) * u i)^h / (h.factorial : ℂ)) := by
  let φ := (eval (Sum.elim v u)).comp (MvPolynomial.map σ)
  let y := ∑ i, (a i : ℂ) * u i
  let x := (j : ℂ) / (N : ℂ) * y
  let c := ∏ i, σ (ζ i : F) ^ a i
  have hy : φ (markedTorusLinear I F a) = y := by
    simp [φ, markedTorusLinear, y]
  have hc (n : ℕ) : φ (C ((n.factorial : F)⁻¹)) = (n.factorial : ℂ)⁻¹ := by
    simp [φ]
  have hl (h : ℕ) : φ (characterLayer I j N ζ a h) = c * (x^h / (h.factorial : ℂ)) :=
    characterLayer_eval σ v u j N ζ a h
  let b := fun k : ℕ => (c * ∑ h ∈ Finset.range (cut-k+1), x^h / (h.factorial : ℂ)) *
    (y^k * (k.factorial : ℂ)⁻¹)
  have hs := markedAxis_hasSum t w cut
    (fun k => φ (boundedMarkedTorusPolynomial I j N ζ a t k cut)) b (by
      intro k
      unfold boundedMarkedTorusPolynomial markedTorusPolynomial
      by_cases hk : k t ≤ cut
      · by_cases hz : ∀ i, i ≠ t → k i = 0
        · rw [ite_eq_left hk, ite_eq_left hz, ite_eq_left ⟨hk,hz⟩, map_mul, map_mul, map_pow, hy, hc]
          simp only [jetCut, map_sum, hl, b, Finset.mul_sum]
        · simp [hk, hz]
      · simp [hk])
  change HasSum (fun k => φ (boundedMarkedTorusPolynomial I j N ζ a t k cut) *
    ∏ i, w i ^ k i) (c * ∑ h ∈ Finset.range (cut+1),
      (((j : ℂ) / (N : ℂ) + w t) * y)^h / (h.factorial : ℂ))
  simp_rw [add_mul]
  rw [markedTaylor_add, Finset.mul_sum]
  convert hs using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold b x
  rw [mul_pow]
  ring

set_option maxHeartbeats 800000 in
theorem correctedTorusJet_hasSum (τ : F →+* ℂ) (x : I ⊕ T → F)
    (j N : ℕ) (ζ : T → Fˣ) (a : T → ℤ) (t : Fin d)
    (W : Fin d → MvPolynomial (I ⊕ T) F) (cut : ℕ) (w : Fin d → ℂ) :
    HasSum (fun k => τ (eval x (correctedTorusJet I j N ζ a t W cut k)) *
      ∏ i, w i ^ k i)
      (((∏ i, τ (ζ i : F) ^ a i) *
        ∑ h ∈ Finset.range (cut+1),
          ((((j : ℂ) / (N : ℂ)) + w t) * ∑ i, (a i : ℂ) * τ (x (.inr i)))^h /
            (h.factorial : ℂ)) * Complex.exp (∑ i, τ (eval x (W i)) * w i)) := by
  let v := fun i => τ (x (.inl i))
  let u := fun i => τ (x (.inr i))
  have he : (eval (Sum.elim v u)).comp (MvPolynomial.map τ) = τ.comp (eval x) := by
    ext i
    · simp
    · cases i <;> simp [v, u]
  have hp (P : MvPolynomial (I ⊕ T) F) :
      eval (Sum.elim v u) (MvPolynomial.map τ P) = τ (eval x P) :=
    DFunLike.congr_fun he P
  have hm := boundedMarkedTorusPolynomial_hasSum τ v u j N ζ a t w cut
  simp only [hp] at hm
  let b := fun k : Fin d → ℕ => ∏ i, (W i ^ k i * C (((k i).factorial : F)⁻¹))
  have hb : HasSum (fun k => τ (eval x (b k)) * ∏ i, w i ^ k i)
      (Complex.exp (∑ i, τ (eval x (W i)) * w i)) := by
    simpa only [b, map_prod, map_mul, map_pow, eval_C, map_inv₀, map_natCast,
      Q484.Smooth.stationJetCoeff, Complex.ofReal_one, one_pow, mul_one, one_mul,
      div_eq_mul_inv] using Q484.Readout.stationSeries (fun _ : Unit => (1 : ℂ))
        (fun _ i => τ (eval x (W i))) () 1 w
  refine (jetConvolution_hasSum τ
    (fun k => eval x (boundedMarkedTorusPolynomial I j N ζ a t k cut))
    (fun k => eval x (b k)) w hm hb).congr_fun ?_
  intro k
  simp only [correctedTorusJet, jetConvolution, map_sum, map_mul,
    boundedMarkedTorusPolynomial, b]

end
end Q484.Mixed
