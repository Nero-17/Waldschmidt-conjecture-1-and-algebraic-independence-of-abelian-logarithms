import Q484.Katz.Entry77ExpandDen
import Q484.Katz.Entry77ExpandBounds
import Q484.HeightFull.ChosenJetIdealRows
import Q484.HeightFull.PureJetRightReceive

namespace Q484.HeightGrid
open Q484.Local Q484.Smooth Q484.Mixed NumberField IsDedekindDomain Q484.Division
open Q484.Katz Q484.Signed.Direct Q484.CompareFull MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 2500000

theorem entry75JinPolyCosts {F I S V W T : Type} [Field F] [NumberField F] [Fintype S]
    [AddCommGroup I] {d : ℕ} [Fintype I] [DecidableEq I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]
    (J cut : ℕ) (support : S → (Fin d → ℕ) → Finset T)
    (coeff : S → (Fin d → ℕ) → T → F) (words : S → (Fin d → ℕ) → T → List W)
    (approx : I → W → MvPolynomial V F) (D E : Ideal (𝓞 F)) (r d₀ : ℕ)
    (n : ℕ) (hn : 0 < n) (hnD : (n : 𝓞 F) ∈ D * E^r)
    (hc : ∀ u k, (∑ j, k j) ≤ J → ∀ t ∈ support u k, IdealClears D (coeff u k t))
    (hp : ∀ y w, gridIdealClear E (approx y w))
    (hl : ∀ u k, (∑ j, k j) ≤ J → ∀ t ∈ support u k, (words u k t).length ≤ r)
    (hd : r * d₀ ≤ cut + J)
    (M H g : ℝ) (hm : 1 ≤ M) (hh : 0 ≤ H) (hg : 0 ≤ g)
    (ha : ∀ (τ : F →ₐ[ℚ] ℂ) y w, (approx y w).totalDegree ≤ d₀ ∧ nodeMass τ 1 (approx y w) ≤ M)
    (ht : ∀ (τ : F →ₐ[ℚ] ℂ) u k, (∑ j, k j) ≤ J → ∀ t ∈ support u k, ‖τ (coeff u k t)‖ ≤ H)
    (hmass : ∀ u k, (∑ j, k j) ≤ J → ((support u k).card : ℝ) * (H * M^r) ≤ Real.exp g)
    (R polyCost polyRecv polyArch : ℝ) (sample : Finset I) (p B : ℕ)
    (hs : sample.Nonempty) (hs' : p^2 ≤ sample.card) (hR : R^31 ≤ (p:ℝ))
    (height recvHeight : ℝ) (hheight : 0 ≤ height) (hv : 0 ≤ recvHeight)
    (hnum : (n:ℝ) ≤ (2:ℝ)^recvHeight)
    (hcost : normalizedLogNorm (D * E^r) + g ≤ height)
    (hB : ballThreshold F + sample.card * height ≤ B * Real.log 2)
    (hcst : (B + (height / Real.log 2 + recvHeight)) * Real.log 2 ≤ polyCost)
    (hrecv : (B : ℝ) ≤ polyRecv) (hr : recvHeight ≤ polyRecv)
    (harch : g / Real.log 2 ≤ polyArch) :
    let poly := fun u y k => entry77Expand (support u k) (C ∘ coeff u k) (words u k) (approx y)
    jetRowCosts q place J (fun u y k m => (poly u y k).coeff m) R 0 polyCost polyRecv polyArch ∧
      ∀ u y k, (∑ i, k i) ≤ J → (poly u y k).totalDegree ≤ cut + J := by
  intro poly
  have hD : D * E^r ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hnD
    exact (Nat.cast_ne_zero.mpr hn.ne') hnD
  have clear (u y k) (hk : (∑ j, k j) ≤ J) : gridIdealClear (D * E^r) (poly u y k) :=
    entry77ExpandDen _ _ _ _ D E r (hc u k hk) (hp y) (hl u k hk)
  have bounds (τ : F →ₐ[ℚ] ℂ) (u y k) (hk : (∑ j, k j) ≤ J) :=
    entry77ExpandBounds τ (support u k) (coeff u k) (words u k) (approx y) hm hh
      (ha τ y) (ht τ u k hk) (hl u k hk)
  have arch (v : InfinitePlace F) (u y k) (hk : (∑ j, k j) ≤ J) (m : V →₀ ℕ) :
      ‖v.embedding ((poly u y k).coeff m)‖ ≤ Real.exp g := by
    have h : nodeMass v.embedding.toRatAlgHom 1 (poly u y k) ≤ Real.exp g :=
      (bounds v.embedding.toRatAlgHom u y k hk).2.trans (hmass u k hk)
    rw [gridNodeSimplex] at h
    have hh' := (simplexMass_partial _ {m}).trans h
    rw [Finset.sum_singleton, coeff_map] at hh'
    exact hh'
  have cost : normalizedLogNorm (D * E^r) +
      coefficientCost ∅ (fun _ => 0) (fun _ : InfinitePlace F => g) ≤ height := by
    simpa only [coefficientCost, Finset.sum_empty, zero_add, ← Finset.sum_mul,
      infinite_weight_normalized, one_mul] using hcost
  refine ⟨?_,fun u y k hk => (bounds (IsAlgClosed.lift : F →ₐ[ℚ] ℂ) u y k hk).1.trans hd⟩
  refine chosenJetIdealRows q place J _ R 0 polyCost polyRecv polyArch sample p B
    (fun _ => ∅) (fun _ => ∅) height 0 recvHeight polyArch
    (fun _ => D * E^r) (D * E^r) (fun _ _ => g) (fun _ => g)
    (fun _ => hD) hD (fun u y k hk m => clear u y k hk m)
    (fun _ _ => hg) (fun _ => hg) arch (fun v u y _ => arch v u y)
    (fun _ _ _ _ _ h => h) ?_ (fun _ => cost) ?_
  · intro v u y _ k hk m
    exact (naturalClearReceive q _ hn _ ((clear u y k hk m).restrict
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hnD)))).trans hnum
  · refine ⟨hs,hs',hR,by simp,by simp,hheight,hB,le_rfl,by simp,hv,fun _ => harch,?_,?_,?_⟩
    · simp only [pow_zero, Real.log_one, zero_div, add_zero]
      exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl
        (add_le_add (div_le_div_of_nonneg_right cost (Real.log_pos (by norm_num : (1:ℝ)<2)).le)
          le_rfl)) (Real.log_pos (by norm_num : (1:ℝ)<2)).le).trans hcst
    · rw [pow_zero,mul_one,← Real.rpow_natCast] <;> try positivity
      exact max_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hrecv)
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr)
    · simp

#print axioms entry75JinPolyCosts
end Q484.HeightGrid

