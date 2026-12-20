import Q484.Unnumbered.EqualSide

namespace Q484.Tensor

theorem appANonrealLogN6 : ∃ b : ℂ, Complex.exp b = (-2 : ℂ)^1 ∧ b.im ≠ 0 := by
  have h : Complex.exp (Complex.log (-2 : ℂ)) = -2 :=
    Complex.exp_log (by norm_num)
  refine ⟨Complex.log (-2 : ℂ), by simpa using h, ?_⟩
  intro hi
  have hr : ((Complex.log (-2 : ℂ)).re : ℂ) = Complex.log (-2 : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hi]
  rw [← hr, ← Complex.ofReal_exp] at h
  have he := congrArg Complex.re h
  change Real.exp (Complex.log (-2 : ℂ)).re = (-2 : ℂ).re at he
  norm_num only [Complex.neg_re, Complex.re_ofNat] at he
  linarith [Real.exp_pos (Complex.log (-2 : ℂ)).re]

noncomputable def appACoordinatesN6 {κ : Type} {r : ℕ}
    (a : Fin r → Option κ → ℤ) : (Fin r → ℂ) →ₗ[ℂ] (Option κ → ℂ) where
  toFun s i := ∑ j, s j * (a j i : ℂ)
  map_add' s t := by
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c s := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

/-- The closest vector supplies a single coefficient tuple for all nine entries,
including the equality case at the distance threshold. -/
theorem appACoordinateN6 {κ : Type} [Fintype κ] {r m : ℕ}
    (e : Option κ ≃ Fin 3 × Fin 3) (a : Fin r → Option κ → ℤ)
    (z H : ℤ)
    (hd : Metric.infDist (fun i => (sepZ (2*Real.pi*Complex.I) z -
      (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) (e i).1 (e i).2)
      ((appACoordinatesN6 a).range : Set (Option κ → ℂ)) ≤ 1 / 2^m) :
    ∃ s : Fin r → ℂ, ∀ i, ‖(sepZ (2*Real.pi*Complex.I) z -
      (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) (e i).1 (e i).2 -
      ∑ j, s j * (a j i : ℂ)‖ ≤ 1 / 2^m := by
  classical
  let v := fun i => (sepZ (2*Real.pi*Complex.I) z -
      (((z:ℂ)^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1) (e i).1 (e i).2
  have hclosed := (appACoordinatesN6 a).range.closed_of_finiteDimensional
  obtain ⟨w, hw, he⟩ := hclosed.exists_infDist_eq_dist
    ⟨0, (appACoordinatesN6 a).range.zero_mem⟩ v
  obtain ⟨s, rfl⟩ := (show ∃ s, appACoordinatesN6 a s = w from hw)
  have hb := he.ge.trans hd
  rw [dist_eq_norm] at hb
  exact ⟨s, fun i => (norm_le_pi_norm (v - appACoordinatesN6 a s) i).trans hb⟩

#print axioms appACoordinateN6
#print axioms appANonrealLogN6
end Q484.Tensor

