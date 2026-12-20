import Mathlib
namespace Q484.CrystalFull
variable (p : ℕ) [Fact p.Prime] (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K]
set_option maxHeartbeats 1800000
set_option Elab.async false

theorem transport_cp_isometry :
    ∃ ι : K →+* ℂ_[p], Isometry ι ∧
      ∀ a : ℚ_[p], ι (algebraMap ℚ_[p] K a) = algebraMap ℚ_[p] ℂ_[p] a := by
  let j : K →ₐ[ℚ_[p]] PadicAlgCl p := IsAlgClosed.lift
  let ι := (algebraMap (PadicAlgCl p) ℂ_[p]).comp j.toRingHom
  have norm (x : K) : ‖ι x‖ = ‖x‖ := by
    change ‖(j x : ℂ_[p])‖ = ‖x‖
    rw [PadicComplex.norm_extends, ← PadicAlgCl.spectralNorm_eq,
      NormedAlgebra.norm_eq_spectralNorm ℚ_[p] x]
    simp only [spectralNorm,minpoly.algHom_eq j j.injective]
  refine ⟨ι, Isometry.of_dist_eq (fun x y => ?_), ?_⟩
  · rw [dist_eq_norm,dist_eq_norm,← map_sub,norm]
  · intro a
    change algebraMap (PadicAlgCl p) ℂ_[p] (j (algebraMap ℚ_[p] K a)) = _
    rw [j.commutes,← IsScalarTower.algebraMap_apply]

theorem transport_cp_marked {k F : Type} [Field k] [Field F] [Algebra k F]
    [Algebra.IsAlgebraic k F] (σ : k →+* K) :
    ∃ (ι : K →+* ℂ_[p]) (τ : F →+* ℂ_[p]), Isometry ι ∧
      (∀ a : ℚ_[p], ι (algebraMap ℚ_[p] K a) = algebraMap ℚ_[p] ℂ_[p] a) ∧
      τ.comp (algebraMap k F) = ι.comp σ ∧
      ∀ x : k, ‖τ (algebraMap k F x)‖ = ‖σ x‖ := by
  obtain ⟨ι,hi,hq⟩ := transport_cp_isometry p K
  letI : Algebra k ℂ_[p] := (ι.comp σ).toAlgebra
  let τ : F →ₐ[k] ℂ_[p] := IsAlgClosed.lift
  refine ⟨ι,τ.toRingHom,hi,hq,RingHom.ext (fun x => τ.commutes x),?_⟩
  intro x
  change ‖τ (algebraMap k F x)‖ = _
  rw [τ.commutes]
  change ‖ι (σ x)‖ = _
  simpa only [map_zero,dist_zero_right] using hi.dist_eq (σ x) 0
#print axioms transport_cp_isometry
#print axioms transport_cp_marked
end Q484.CrystalFull
