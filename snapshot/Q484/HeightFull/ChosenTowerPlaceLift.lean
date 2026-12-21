import Q484.Katz.Entry77MarkedLift
namespace Q484.CompareFull.Split
open Q484.Katz Q484.Division NumberField IsDedekindDomain
open scoped NumberField
theorem chosenTowerPlaceLift {Base Cp : Type} [Field Base] [NumberField Base]
    [NormedField Cp] [CompleteSpace Cp] [IsUltrametricDist Cp]
    (F : Type) [Field F] [NumberField F] [Algebra Base F]
    (p : ℕ) [hp : Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → F →+* Cp)
    (hπ : ‖(p : Cp)‖ = (p : ℝ)⁻¹)
    (hplace : ∀ v, markedPlace (σ v) = v.val) :
    ∃ ρ : ∀ v, receiveField F p place v →+* Cp,
      (∀ v a, ‖ρ v a‖ = ‖a‖) ∧ ∀ v a, ρ v (algebraMap F _ a) = σ v a := by
  apply entry77PlaceLift F p place σ
  intro v a
  let τ := algebraMap F (receiveField F p place v)
  rw [← norm_valuedCompletion]
  suffices he : entry77Abs τ = entry77Abs (σ v) from (DFunLike.congr_fun he a).symm
  apply entry77NormEqual _ _ (x := (p : F)⁻¹)
  · change 1 < ‖τ _‖
    rw [map_inv₀,map_natCast,norm_inv,receive_norm_cast,inv_inv]
    exact_mod_cast hp.out.one_lt
  · change ‖σ v _‖ = ‖τ _‖
    rw [map_inv₀,map_inv₀,map_natCast,map_natCast,norm_inv,norm_inv,hπ,receive_norm_cast]
  intro y
  change ‖algebraMap F (receiveField F p place v) y‖ ≤ 1 ↔ ‖σ v y‖ ≤ 1
  have eq : (⟨markedPlace (σ v), markedPlace_isPrime (σ v),
      markedPlace_ne_bot (σ v) hp.out hπ⟩ : HeightOneSpectrum (𝓞 F)) =
      vPrime (NeZero.ne place) v := by
    ext1
    exact hplace v
  rw [receive_ball,entry77MarkedBall p (σ v) hπ,eq]

#print axioms chosenTowerPlaceLift
end Q484.CompareFull.Split
