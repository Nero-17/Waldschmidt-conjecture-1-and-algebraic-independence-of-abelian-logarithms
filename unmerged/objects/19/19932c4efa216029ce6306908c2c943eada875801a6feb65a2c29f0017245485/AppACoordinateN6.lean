import Q484.Unnumbered.EqualSide

namespace Q484.Tensor

noncomputable def appACoordinatesN6 {κ : Type} {r : ℕ}
    (a : Fin r → Option κ → ℤ) : (Fin r → ℂ) →ₗ[ℂ] (Option κ → ℂ) where
  toFun s i := ∑ j, s j * (a j i : ℂ)
  map_add' s t := by
    ext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c s := by
    ext i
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
end Q484.Tensor
