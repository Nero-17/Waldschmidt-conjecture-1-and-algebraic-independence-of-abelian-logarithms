import Q484.HeightFull.MarkedLocalLongNorm
namespace Q484.HeightFull
open NumberField IsDedekindDomain Q484.Division Q484.Local
theorem markedLocalLongNormComplete {L F Cp : Type} [Field L] [NumberField L] [Field F] [NumberField F]
    [Algebra L F] [NontriviallyNormedField Cp] [IsUltrametricDist Cp] [CompleteSpace Cp]
    (q : ℕ) [Fact q.Prime] [NormedAlgebra ℚ_[q] Cp]
    (ι : L →+* Cp) (place : Ideal (𝓞 L)) [place.IsMaximal] [place.LiesOver (Ideal.span {(q : ℤ)})]
    (heq : place = markedPlace ι)
    (embedP : ↥(primesOverFinset place (𝓞 F)) → (F →+* Cp))
    (hs : ∀ v z, ‖embedP v z‖ = ‖algebraMap F (receiveField F q place v) z‖) :
    ∀ v z, ‖embedP v (algebraMap L F z)‖ = ‖ι z‖ := by
  let C := AlgebraicClosure Cp
  letI := spectralNorm.nontriviallyNormedField Cp C
  letI := spectralNorm.normedAlgebra Cp C
  letI : IsUltrametricDist C := IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm.mpr (isNonarchimedean_spectralNorm (K := Cp) (L := C))
  letI : Algebra L C := ((algebraMap Cp C).comp ι).toAlgebra
  have hn : ‖(q : C)‖ = (q : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap Cp C) q, norm_algebraMap',
      ← map_natCast (algebraMap ℚ_[q] Cp) q, norm_algebraMap', Padic.norm_p]
  have he : place = markedPlace (algebraMap L C) := by
    rw [heq]
    ext a
    rw [mem_markedPlace, mem_markedPlace]
    change _ ↔ ‖algebraMap Cp C (ι _)‖ < 1
    rw [norm_algebraMap']
  obtain ⟨σ,_,hσ⟩ := placeEmbedding L F C q hn place he
  intro v z
  rw [hs, ← hσ, AlgHom.commutes]
  exact norm_algebraMap' C (ι z)
#print axioms markedLocalLongNormComplete
end Q484.HeightFull




