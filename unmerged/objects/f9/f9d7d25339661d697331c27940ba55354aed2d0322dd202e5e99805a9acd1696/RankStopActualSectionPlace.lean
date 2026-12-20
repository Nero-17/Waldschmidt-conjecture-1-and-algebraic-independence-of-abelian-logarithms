import Q484.HeightFull.RankStopActualPlace
import Q484.HeightFull.RankStopActualField
namespace Q484.Height
open Q484.CompareFull.Split Q484.Upper Q484.Division Filter NumberField IsDedekindDomain
open scoped Classical
variable {L K Cp : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
  [NormedField Cp] [IsUltrametricDist Cp] (p : ℕ) [hp : Fact p.Prime] [nc : NormedAlgebra ℚ_[p] Cp]

include nc in
theorem rankStopActualSectionPlace [IsAlgClosed Cp] [Algebra.IsAlgebraic L K]
    (embL : L →+* Cp) :
    (markedPlace embL).IsMaximal ∧ (markedPlace embL).LiesOver (Ideal.span {(p : ℤ)}) ∧
    (Ideal.span {(p : ℤ)}).IsMaximal ∧
    ∃ embK : K →+* Cp, embK.comp (algebraMap L K) = embL ∧
      markedPlace (embK.comp (algebraMap L K)) ≠ ⊥ := by
  obtain ⟨a,b,c⟩ := rankStopActualPlace p embL
  letI : Algebra L Cp := embL.toAlgebra
  let j : K →ₐ[L] Cp := IsAlgClosed.lift
  have he : j.toRingHom.comp (algebraMap L K) = embL := RingHom.ext fun x => j.commutes x
  refine ⟨a,b,c,j.toRingHom,he,?_⟩
  rw [he]
  exact markedPlace_ne_bot embL hp.out (by
    rw [← map_natCast (algebraMap ℚ_[p] Cp) p, norm_algebraMap', Padic.norm_p])

variable [Algebra L ℂ]
include hp nc in
theorem rankStopActualSectionField (embK : K →+* Cp)
    (imag : L) (himag : algebraMap L ℂ imag = Complex.I)
    (τK : K →ₐ[L] ℂ) (fields : ℕ → IntermediateField L K)
    [fin : ∀ t, FiniteDimensional L (fields t)] [normal : ∀ t, Normal L (fields t)]
    (seq : ℕ → ℕ) (eF : ℕ) :
    letI : ∀ t, NumberField (fields t) := fun t => towerNumberField L (fields t)
    letI : ∀ t, IsGalois L (fields t) := fun t => towerGalois L (fields t)
    let place := markedPlace (embK.comp (algebraMap L K))
    (∀ᶠ t in atTop, (Module.finrank ℚ (fields t) : ℝ) +
      Q484.Division.rootDiscr (fields t) ≤ (seq t : ℝ)^eF) →
    ∀ᶠ t in atTop,
      algebraMap L ℂ imag = Complex.I ∧
      (Module.finrank ℚ (fields t) : ℝ) + Q484.Division.rootDiscr (fields t) ≤
        1*(seq t : ℝ)^eF ∧
      (∀ a : L, ((τK.comp (fields t).val).restrictScalars ℚ)
        (algebraMap L (fields t) a) = algebraMap L ℂ a) ∧
      Nonempty ↥(primesOverFinset place (𝓞 (fields t))) ∧
      ∀ (U : Type) (N : ℕ), Nonempty (↥(primesOverFinset place (𝓞 (fields t))) ×
        (U → Fin (N+1)) × (fields t →ₐ[L] ℂ)) := by
  letI : ∀ t, NumberField (fields t) := fun t => towerNumberField L (fields t)
  let place := markedPlace (embK.comp (algebraMap L K))
  intro size
  filter_upwards [rankStopActualField imag himag τK fields seq eF size] with t ht
  haveI hv : Nonempty ↥(primesOverFinset place (𝓞 (fields t))) :=
    rankStopActualOver (Base:=L) (F:=fields t) p embK
  exact ⟨ht.1,ht.2.1,ht.2.2.1,hv,fun U N =>
    rankStopActualProduct ((τK.comp (fields t).val).restrictScalars ℚ) ht.2.2.1 _ U N⟩

#print axioms rankStopActualSectionPlace
#print axioms rankStopActualSectionField
end Q484.Height

