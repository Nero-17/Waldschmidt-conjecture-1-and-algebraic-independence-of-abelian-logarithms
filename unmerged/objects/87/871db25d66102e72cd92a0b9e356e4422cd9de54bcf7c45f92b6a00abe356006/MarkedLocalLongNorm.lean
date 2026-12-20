import Q484.Local.PlaceEmbedding
namespace Q484.HeightFull
open NumberField IsDedekindDomain Q484.Division Q484.Local
theorem markedLocalLongNorm {L F Cp : Type} [Field L] [NumberField L] [Field F] [NumberField F]
    [Algebra L F] [NormedField Cp] [IsUltrametricDist Cp] [IsAlgClosed Cp]
    (q : ℕ) [Fact q.Prime] [NormedAlgebra ℚ_[q] Cp]
    (ι : L →+* Cp) (place : Ideal (𝓞 L)) [place.IsMaximal] [place.LiesOver (Ideal.span {(q : ℤ)})]
    (heq : place = markedPlace ι)
    (embedP : ↥(primesOverFinset place (𝓞 F)) → (F →+* Cp))
    (hs : ∀ v z, ‖embedP v z‖ = ‖algebraMap F (receiveField F q place v) z‖) :
    ∀ v z, ‖embedP v (algebraMap L F z)‖ = ‖ι z‖ := by
  letI : Algebra L Cp := ι.toAlgebra
  have hn : ‖(q : Cp)‖ = (q : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[q] Cp) q, norm_algebraMap', Padic.norm_p]
  obtain ⟨σ,_,hσ⟩ := placeEmbedding L F Cp q hn place heq
  intro v z
  rw [hs, ← hσ, AlgHom.commutes]
  rfl
#print axioms markedLocalLongNorm
end Q484.HeightFull
