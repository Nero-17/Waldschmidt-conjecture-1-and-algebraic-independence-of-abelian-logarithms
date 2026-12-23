import Q484.Spectral.MeshFlux

namespace Q484.Spectral
open MeasureTheory Finset

private theorem latticeSnapFluxAbove {D : Type*} [MeasurableSpace D] {μ : Measure D}
    [IsFiniteMeasure μ] {I : Type*} [Fintype I] {r : ℕ}
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (R : ℕ) (hR : 0 < R)
    (sites : I → Finset (Fin r)) (hne : ∀ e, (sites e).Nonempty)
    (bits : I → ℝ) (hb : ∀ e, 0 ≤ bits e)
    (a : D → D) (ha : MeasurePreserving a μ μ)
    (g : D → (ℝ × ℝ) →ₗ[ℝ] ℝ) (hanti : ∀ d v, g (a d) v = -g d v)
    (hg : ∀ v, Integrable (fun d => g d v) μ)
    (hs : ∀ e, Integrable (fun d => (sites e).sup' (hne e) (fun j => g d (x j))) μ)
    (i : I → D → Fin r) (hi : ∀ e d, i e d ∈ sites e)
    (hmax : ∀ e d, ∀ j ∈ sites e, g d (x j) ≤ g d (x (i e d)))
    (δ : ℝ) (hδ : 0 < δ)
    (hproj : ∀ d p q, g d p - g d q ≤ cartesianLength p q)
    (hint : Integrable (fun d => ∑ _k : Fin (R^3), ∑ e, ∑ j ∈ (sites e).erase (i e d),
      ∑ y ∈ freeChecks R (sites e) j,
        g d (sweepSnap δ ((R:ℝ)⁻¹ • latticePoint x origin y)) * bits e) μ) :
    ∫ d, ∑ _k : Fin (R^3), ∑ e, ∑ j ∈ (sites e).erase (i e d),
      ∑ y ∈ freeChecks R (sites e) j,
        g d (sweepSnap δ ((R:ℝ)⁻¹ • latticePoint x origin y)) * bits e ∂μ ≤
    (R:ℝ)^(r+2) * ((∑ e, bits e * ∫ d, (sites e).sup' (hne e) (fun j => g d (x j)) ∂μ) +
      μ.real Set.univ * 2 * δ * ∑ e, ((sites e).card : ℝ) * r * bits e) := by
  let B := (∑ e, ((sites e).card : ℝ) * r * bits e) * (R:ℝ)^(r+2)
  have hf (e : I) (_ : e ∈ univ) : Integrable (fun d =>
      ∑ j ∈ (sites e).erase (i e d), ∑ y ∈ freeChecks R (sites e) j,
        g d (latticePoint x origin y) / R * bits e) μ := by
    refine (Integrable.add (((hg (inputRemainder x origin R (sites e))).div_const
      (R : ℝ)).mul_const (bits e)) ((hs e).const_mul ((R : ℝ)^r / R * bits e))).congr ?_
    exact Filter.Eventually.of_forall fun d =>
      (free_flux_max x origin R (sites e) (i e d) (hi e d) (g d) (hmax e d) (bits e)).symm
  have hex : Integrable (fun d => ∑ _k : Fin (R^3), ∑ e, ∑ j ∈ (sites e).erase (i e d),
      ∑ y ∈ freeChecks R (sites e) j, g d (latticePoint x origin y) / R * bits e) μ :=
    integrable_finsetSum _ fun _ _ => integrable_finsetSum _ hf
  have h := integral_mono (hint.sub hex) (integrable_const (μ := μ) (2*δ*B))
  have hp : ∀ d, (∑ _k : Fin (R^3), ∑ e, ∑ j ∈ (sites e).erase (i e d),
      ∑ y ∈ freeChecks R (sites e) j,
        g d (sweepSnap δ ((R:ℝ)⁻¹ • latticePoint x origin y)) * bits e) -
      (∑ _k : Fin (R^3), ∑ e, ∑ j ∈ (sites e).erase (i e d),
      ∑ y ∈ freeChecks R (sites e) j, g d (latticePoint x origin y) / R * bits e) ≤ 2*δ*B := by
    intro d
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sweepCapacity_bound R sites bits hb (fun e => i e d)) (by positivity : 0 ≤ 2*δ))
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sweepCapacity,
      card_product, Nat.cast_mul, Nat.cast_pow, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun e _ => sum_le_sum fun j _ => ?_
    rw [show 2 * δ * ((↑(freeChecks R (sites e) j).card : ℝ) * (R:ℝ)^3 * bits e) =
        ∑ _y ∈ freeChecks R (sites e) j, (R:ℝ)^3 * (2*δ * bits e) by
          rw [sum_const, nsmul_eq_mul]; ring]
    refine sum_le_sum fun y _ => ?_
    rw [← mul_sub, ← sub_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (hb e)
    have rev (p : ℝ × ℝ) : g d (sweepSnap δ p) - g d p ≤ 2*δ := by
      have hlen := (hproj (a d) p (sweepSnap δ p)).trans (sweepSnap_length hδ p)
      rw [hanti, hanti] at hlen
      linarith only [hlen]
    simpa only [map_smul, smul_eq_mul, div_eq_inv_mul] using
      rev ((R:ℝ)⁻¹ • latticePoint x origin y)
  specialize h hp
  simp only [Pi.sub_apply] at h
  rw [integral_sub hint hex, integrated_sweep_flux x origin R hR sites hne bits a ha g
    hanti hg hs i hi hmax, integral_const, smul_eq_mul] at h
  unfold B at h
  linarith only [h]

end Q484.Spectral

namespace Q484.Spectral
open MeasureTheory Finset Real Filter
noncomputable section
attribute [local instance] FixedPorts.positive

variable {D : Type} [MeasurableSpace D] {μ : Measure D}
  {J : Type} [Fintype J] {r : ℕ} (P : ∀ R, J → FixedPorts r R)
  (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
  (g : D → (ℝ × ℝ) →ₗ[ℝ] ℝ) (i : J → D → Fin r)

theorem meshFluxUpper [IsFiniteMeasure μ]
    (hne : ∀ e, (P 0 e).sites.Nonempty)
    (a : D → D) (ha : MeasurePreserving a μ μ)
    (hanti : ∀ d v, g (a d) v = -g d v)
    (hg : ∀ v, Integrable (fun d => g d v) μ)
    (hs : ∀ e, Integrable (fun d => (P 0 e).sites.sup' (hne e) (fun j => g d (x j))) μ)
    (hi : ∀ e d, i e d ∈ (P 0 e).sites)
    (hmax : ∀ e d, ∀ j ∈ (P 0 e).sites, g d (x j) ≤ g d (x (i e d)))
    (hmeas : ∀ e, Measurable (i e))
    (hproj : ∀ d p q, g d p - g d q ≤ cartesianLength p q)
    (w : ℝ) (hw : w = ∑ e, (log ((P 0 e).m : ℝ) / log 2) *
      ∫ d, (P 0 e).sites.sup' (hne e) (fun j => g d (x j)) ∂μ)
    (δ : ℝ) (hδ : 0 < δ) (R : ℕ) (hr : 0 < R) :
    meshFlux P x origin g i μ δ R ≤
      (R:ℝ)^(r+2) * (w + meshFluxCoefficient P μ * δ) := by
  let bits := fun e => log ((P 0 e).m : ℝ) / log 2
  have hb (e : J) : 0 ≤ bits e := div_nonneg
    (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (P 0 e).m)))
    (log_nonneg (by norm_num))
  have h := latticeSnapFluxAbove x origin R hr (fun e => (P 0 e).sites) hne bits hb a ha g
    hanti hg hs i hi hmax δ hδ hproj
    (latticeFluxIntegrable x origin R (fun e => (P 0 e).sites) bits g hg i hmeas δ)
  unfold meshFluxCoefficient
  rw [hw, mul_right_comm (μ.real Set.univ * 2) _ δ]
  exact h

theorem meshFluxError [IsFiniteMeasure μ]
    (hne : ∀ e, (P 0 e).sites.Nonempty)
    (a : D → D) (ha : MeasurePreserving a μ μ)
    (hanti : ∀ d v, g (a d) v = -g d v)
    (hg : ∀ v, Integrable (fun d => g d v) μ)
    (hs : ∀ e, Integrable (fun d => (P 0 e).sites.sup' (hne e) (fun j => g d (x j))) μ)
    (hi : ∀ e d, i e d ∈ (P 0 e).sites)
    (hmax : ∀ e d, ∀ j ∈ (P 0 e).sites, g d (x j) ≤ g d (x (i e d)))
    (hmeas : ∀ e, Measurable (i e))
    (hproj : ∀ d p q, g d p - g d q ≤ cartesianLength p q)
    (w : ℝ) (hw : w = ∑ e, (log ((P 0 e).m : ℝ) / log 2) *
      ∫ d, (P 0 e).sites.sup' (hne e) (fun j => g d (x j)) ∂μ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ R : ℕ in atTop,
      |meshFlux P x origin g i μ δ R - (R:ℝ)^(r+2) * w| ≤
        (R:ℝ)^(r+2) * (meshFluxCoefficient P μ * δ) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    meshFluxLower P x origin g i hne a ha hanti hg hs hi hmax hmeas hproj w hw δ hδ]
    with R hr hlo
  have hup := meshFluxUpper P x origin g i hne a ha hanti hg hs hi hmax hmeas hproj w hw δ hδ R hr
  rw [mul_sub] at hlo
  rw [mul_add] at hup
  exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hup]⟩

#print axioms meshFluxUpper
#print axioms meshFluxError
end
end Q484.Spectral
