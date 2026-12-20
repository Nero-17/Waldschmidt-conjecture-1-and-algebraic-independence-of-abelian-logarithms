import Q484.Mixed.ClosureCompatible
import Q484.Mixed.ReceiveNorm
import Q484.Division.ReceivePadic
namespace Q484.HeightFull
open NumberField IsDedekindDomain Q484.Division Q484.Mixed
set_option maxHeartbeats 1500000

theorem rankStopSupplyNorm {K : Type} [Field K] [NumberField K]
    (F : Type) [Field F] [NumberField F] [Algebra K F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [IsAlgClosed Cp]
    [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p] Cp] :
    ∃ embedP : ↥(primesOverFinset place (𝓞 F)) → (F →+* Cp),
      ∀ v z, ‖embedP v z‖ = ‖algebraMap F (receiveField F p place v) z‖ := by
  have hn : ‖(p : Cp)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] Cp) p,norm_algebraMap',Padic.norm_p]
  suffices h : ∀ v : ↥(primesOverFinset place (𝓞 F)), ∃ σ : F →+* Cp,
      ∀ z, ‖σ z‖ = ‖algebraMap F (receiveField F p place v) z‖ by
    choose σ hσ using h
    exact ⟨σ,hσ⟩
  intro v
  let P := vPrime (NeZero.ne place) v
  let w := P.asIdeal.under (𝓞 ℚ)
  have hw (a : 𝓞 ℚ) (ha : a ∈ w) : ‖algebraMap ℚ Cp (a : ℚ)‖ < 1 := by
    have hv : P.valuation F (algebraMap ℚ F (a : ℚ)) < 1 := by
      rw [show algebraMap ℚ F (a : ℚ) = algebraMap (𝓞 F) F (algebraMap (𝓞 ℚ) (𝓞 F) a) by rfl]
      exact (P.valuation_lt_one_iff_mem (K := F) (algebraMap (𝓞 ℚ) (𝓞 F) a)).mpr ha
    let R := receiveField F p place v
    have eq : ‖algebraMap ℚ Cp (a : ℚ)‖ = ‖algebraMap F R (algebraMap ℚ F (a : ℚ))‖ := by
      have aux (D : Type) [Field D] [CharZero D] (q : ℚ) : algebraMap ℚ D q = (q : D) := by
        simpa using map_ratCast (algebraMap ℚ D) q
      rw [aux Cp, aux F, map_ratCast,
        norm_ratCast_eq_padic p Cp hn, norm_ratCast_eq_padic p R (receive_norm_cast F p place v)]
    rw [eq]
    by_contra! h
    have h' := receive_compatible F p place v (algebraMap ℚ F (a : ℚ))⁻¹
      (by rw [map_inv₀,norm_inv]; exact inv_le_one_of_one_le₀ h)
    have hnz : algebraMap ℚ F (a : ℚ) ≠ 0 := by
      intro he
      rw [he,map_zero,norm_zero] at h
      exact zero_lt_one.not_ge h
    rw [map_inv₀] at h'
    exact (one_lt_inv₀ (by exact pos_of_ne_zero ((map_ne_zero (P.valuation F)).mpr hnz))).mpr hv |>.not_ge h'
  obtain ⟨σ,hσ⟩ := exists_compatible_embedding (L:=Cp) w hw P
  letI : Algebra K Cp := (σ.toRingHom.comp (algebraMap K F)).toAlgebra
  let τ : F →ₐ[K] Cp := { σ.toRingHom with commutes' := fun _ => rfl }
  exact ⟨τ.toRingHom, receiveNorm p place v τ hn hσ⟩
#print axioms rankStopSupplyNorm
end Q484.HeightFull



