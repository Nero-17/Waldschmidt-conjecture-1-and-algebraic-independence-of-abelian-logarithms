import Q484.JointCrystal.CurveWindowTrace

namespace Q484.JointCrystal

theorem many_real_cost {J : Type} [Fintype J] [Nonempty J]
    (m q : ℕ) (t ideal diam delta overhead γ : ℝ)
    (ht : 0 ≤ t) (hi : 0 ≤ ideal) (hd : 0 ≤ diam) (hd' : 0 ≤ delta)
    (hg : 2 + 4 * delta + 2 * overhead < t * γ)
    (hq : (m : ℝ) * (4 * (1 + t * ideal +
      diam * (Real.log (Fintype.card J) / Real.log 2))) ≤ q) :
    let size := t * ideal + diam * (Real.log (Fintype.card J) / Real.log 2)
    let D := 4 * (1 + size)
    let tol := Real.log 2 / (3 * D)
    0 < D ∧ (m : ℝ) * D ≤ q ∧ tol < 1 ∧
      (3 / Real.log 2) * tol + D⁻¹ < 1 ∧ 0 ≤ size ∧
      ((3 / Real.log 2) * tol + D⁻¹) * size ≤ 1 ∧
      1 + delta * (Real.log 3 / Real.log 2) + overhead < t * γ / 2 := by
  intro size D tol
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 1 ≤ (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos (α := J)
  have hs : 0 ≤ size := add_nonneg (mul_nonneg ht hi)
    (mul_nonneg hd (div_nonneg (Real.log_nonneg hc) h2.le))
  have hD : 0 < D := by unfold D; positivity
  have eq : (3 / Real.log 2) * tol + D⁻¹ = 2 / D := by
    unfold tol
    field_simp
    <;> ring
  rw [eq]
  refine ⟨hD,?_,?_,?_,hs,?_,?_⟩
  · simpa only [D,size,add_assoc] using hq
  · apply (div_lt_iff₀ (by positivity : 0 < 3 * D)).mpr
    unfold D
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  · rw [div_lt_iff₀ hD]
    unfold D
    linarith
  · rw [div_mul_eq_mul_div,div_le_iff₀ hD]
    unfold D
    linarith
  · have h3 : Real.log 3 / Real.log 2 ≤ 2 := by
      rw [div_le_iff₀ h2]
      have h := Real.log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2 * 2)
      rw [Real.log_mul (by norm_num) (by norm_num)] at h
      linarith
    linarith [mul_le_mul_of_nonneg_left h3 hd']

open NumberField Q484.Spectral Q484.Criterion
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] 

set_option maxHeartbeats 1800000 in
theorem many_real_cost_trace {receiving : Prop}
    (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ) (Z : I → E) 
    {F J A : Type} [Field F] [NumberField F] [Fintype J]
    (Y : J → ℝ) (j : J) (hj : Y j = 1) (hy : 1 ≤ frob Y)
    (m q : ℕ) (hm : 0 < (m : ℝ)) (hq : 0 < q)
    (R : Ideal (RingOfIntegers F) → Subring F)
    (frac : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ r ∈ R M,
      ∃ b : RingOfIntegers F, b ∉ M ∧ ∃ y : RingOfIntegers F,
        algebraMap (RingOfIntegers F) F b * r = algebraMap (RingOfIntegers F) F y)
    (B : Residues receiving F J q R)
    (support : J → Finset ℤ) (coeff : J → ℤ → ℤ)
    (rounded : J → ℝ) (hround : rounded = fun i => dyadicTrunc (support i) (coeff i) m)
    (P : (J → ℝ) → ℝ) (diam delta : ℝ) (cmp : twoErrorAt Y P diam delta)
    (s : Finset A) (cost u len : A → ℝ) (C H γ ε scale data ideal δ : ℝ)
    (hstep : ∀ i ∈ s, cost i ≤ u i * C + len i * H + len i * ε)
    (hu : ∑ i ∈ s, u i = 1) (hlen : ∑ i ∈ s, len i = 1 + 2 * γ)
    (hγ : 0 ≤ γ) (hdim : C + H ≤ scale + data + ε)
    (hgap : 1 ≤ scale - 2 * H)
    (hideal : (1 + γ) * scale + data - δ ≤ ideal)
    (hslack : ε + (1 + 2 * γ) * ε + δ ≤ γ / 2)
    (t overhead : ℝ) (ht : 0 ≤ t) (hi : 0 ≤ ideal) (hd : 0 ≤ diam) (hd' : 0 ≤ delta)
    (hq' : (m : ℝ) * (4 * (1 + t * ideal + diam * (Real.log (Fintype.card J) / Real.log 2))) ≤ q) (hY : P Y = t * ideal)
    {L : Type} (places : Finset (Ideal (RingOfIntegers F)))
    (samples : Ideal (RingOfIntegers F) → Finset L)
    (ξ : F) (original : J → F) (lift : Ideal (RingOfIntegers F) → L → F)
    (array : Ideal (RingOfIntegers F) → L → J → F)
    (hX : rawTraceArray B.s B.samples B.ξ B.A B.lift B.T = rawTraceArray places samples ξ original lift array)
    (model : Ideal (RingOfIntegers F) → L → EuclideanSpace ℂ J)
    (err : Ideal (RingOfIntegers F) → L → ℝ) (α β : ℝ)
    (hα : ‖traceVector Y - rawVector ξ original‖ ≤ α)
    (he : ∀ v ∈ places, ∀ i ∈ samples v,
      ‖rawVector (lift v i) (array v i) - model v i‖ ≤ err v i)
    (hβ : ‖(∑ v ∈ places, ∑ i ∈ samples v, model v i) - traceVector rounded‖ ≤ β)
    (htotal : α + (∑ v ∈ places, ∑ i ∈ samples v, err v i) + β ≤ Real.log 2 / (3 * (4 * (1 + (t * ideal + diam * (Real.log (Fintype.card J) / Real.log 2))))))
    (models : W ⊓ LinearMap.ker Φ.toLinearMap < W →
      ∀ y : I → E, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
      Nonempty (ModelData J rounded (P rounded) (t * ∑ i ∈ s, cost i) overhead))
    (hg : 2 + 4 * delta + 2 * overhead < t * γ) :
    Nonempty (Arithmetic W Φ Z m receiving) := by
  letI : Nonempty J := ⟨j⟩
  obtain ⟨hD,hprec,htol,hsmall,hsize,hs,hbudget⟩ :=
    many_real_cost (J := J) m q t ideal diam delta overhead γ ht hi hd hd' hg hq'
  exact arithmetic_of_trace_samples W Φ Z Y j hj hy m q hm hq R frac B support coeff
    rounded hround P diam delta cmp s cost u len C H γ ε scale data ideal δ hstep hu hlen
    hγ hdim hgap hideal hslack t overhead _ _ ht hD hprec hY places samples ξ original
    lift array hX model err α β hα he hβ htotal models htol hsmall hsize hs hbudget

end Q484.JointCrystal

