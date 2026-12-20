import Q484.CrystalFull.ManyTorsionIntegral
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

namespace Q484.CrystalFull
open NumberField Q484.Crystal
set_option maxHeartbeats 2400000

theorem manyTorsionLocal {F : Type} [Field F] [NumberField F] [DecidableEq F]
    (w : Ideal (𝓞 F)) [hw : w.IsMaximal] :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsIntegrallyClosed O)
      (_ : IsLocalRing O) (_ : Algebra (𝓞 F) O) (_ : Algebra O F)
      (_ : IsScalarTower (𝓞 F) O F) (_ : IsFractionRing O F) (_ : IsLocalization.AtPrime O w),
      (∀ x ∈ w, IsLocalRing.residue O (algebraMap (𝓞 F) O x) = 0) ∧
      ∀ (W : WeierstrassCurve O) (N : ℕ), (N : 𝓞 F) ∉ w →
        ∀ P : (W.map (algebraMap O F)).toAffine.Point, P ≠ 0 → N • P = 0 →
          ∃ a : O, algebraMap O F a = affineCoords _ P false := by
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) :=
    ⟨w, inferInstance, Ring.ne_bot_of_isMaximal_of_not_isField hw (RingOfIntegers.not_isField F)⟩
  let S := Localization.subalgebra.ofField F w.primeCompl w.primeCompl_le_nonZeroDivisors
  letI : IsDedekindDomain S := IsLocalization.AtPrime.isDedekindDomain (𝓞 F) w S
  letI : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S w
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro x hx
    rw [IsLocalRing.residue_eq_zero_iff]
    change ¬ IsUnit (algebraMap (𝓞 F) S x)
    exact fun h => (IsLocalization.AtPrime.isUnit_to_map_iff S w x).mp h hx
  intro W N hn P hp kill
  letI : NormedField F := (HeightOneSpectrum.adicAbv F v).toNormedField
  letI : IsUltrametricDist F := IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm.mpr
    (HeightOneSpectrum.isNonarchimedean_adicAbv F v)
  apply manyTorsionIntegral W N _ _ P hp kill
  · change HeightOneSpectrum.adicAbv F v (N : F) = 1
    have he : v.valuation F (N : F) = 1 := by
      simpa only [map_natCast] using (v.valuation_eq_one_iff_notMem (K := F) (r := (N : 𝓞 F))).mpr hn
    rw [HeightOneSpectrum.adicAbv_def, he, map_one]
    rfl
  · intro x
    change HeightOneSpectrum.adicAbv F v x ≤ 1 ↔ _
    rw [HeightOneSpectrum.adicAbv_def]
    have e : v.valuation F x ≤ 1 ↔ x ∈ S := by
      rw [← Valuation.mem_valuationSubring_iff, ← v.valuationSubringAtPrime_eq_valuationSubring (K := F)]
      exact Iff.rfl
    refine (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal v)).trans
      (e.trans ?_)
    exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, fun ⟨a,h⟩ => h ▸ a.property⟩

#print axioms manyTorsionLocal
end Q484.CrystalFull
