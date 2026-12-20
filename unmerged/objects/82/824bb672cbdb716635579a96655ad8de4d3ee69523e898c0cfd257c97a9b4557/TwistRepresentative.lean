import Q484.Division.MarkedAbove
import Q484.Division.Places
namespace Q484.Height
open NumberField IsDedekindDomain Q484.Division
open scoped Pointwise
variable {F M L C : Type} [Field F] [NumberField F] [Field M] [NumberField M]
    [Field L] [NormedField C] [IsUltrametricDist C]
    [Algebra F M] [FiniteDimensional F M] [IsGalois F M]
    [Algebra F L] [Algebra M L] [IsScalarTower F M L]
    [Algebra.IsAlgebraic F L] [IsAlgClosed L]

set_option maxHeartbeats 2000000 in
theorem twist_place_representative (ι : L →+* C)
    (v : Ideal (𝓞 M)) [v.IsPrime] [v.LiesOver (markedPlace (ι.comp (algebraMap F L)))] :
    ∃ σ : L →+* C, (∀ a : F, σ (algebraMap F L a) = ι (algebraMap F L a)) ∧
      markedPlace (σ.comp (algebraMap M L)) = v := by
  let w := markedPlace (ι.comp (algebraMap M L))
  have : w.IsPrime := markedPlace_isPrime _
  have : w.LiesOver (markedPlace (ι.comp (algebraMap F L))) :=
    markedPlace_above _ _ (fun x => by simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply F M L])
  have : Normal F L := normal_iff.mpr fun x =>
    ⟨(Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral, IsAlgClosed.splits _⟩
  obtain ⟨g,hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (markedPlace (ι.comp (algebraMap F L))) v w (M ≃ₐ[F] M)
  refine ⟨ι.comp (g.liftNormal L).toRingEquiv.toRingHom,
    fun a => congrArg ι ((g.liftNormal L).commutes a), ?_⟩
  ext x
  rw [mem_markedPlace]
  change ‖ι (g.liftNormal L (algebraMap M L (algebraMap (𝓞 M) M x)))‖ < 1 ↔ _
  rw [AlgEquiv.liftNormal_commutes]
  change g • x ∈ w ↔ x ∈ v
  rw [← hg,Ideal.smul_mem_pointwise_smul_iff]

end Q484.Height
