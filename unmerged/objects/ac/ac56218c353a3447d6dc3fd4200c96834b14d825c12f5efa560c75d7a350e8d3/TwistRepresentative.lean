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

omit [IsGalois F M] in
theorem twist_place_finite (ι : L →+* C)
    (v : Ideal (𝓞 M)) [v.IsPrime] [v.LiesOver (markedPlace (ι.comp (algebraMap F L)))] :
    ∃ σ : L →+* C, (∀ a : F, σ (algebraMap F L a) = ι (algebraMap F L a)) ∧
      markedPlace (σ.comp (algebraMap M L)) = v := by
  let D := IntermediateField.normalClosure F M L
  have : Normal F L := normal_iff.mpr fun x =>
    ⟨(Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral, IsAlgClosed.splits _⟩
  letI : NumberField D := NumberField.of_module_finite F D
  have : IsGalois F D := ⟨inferInstance,inferInstance⟩
  obtain ⟨w⟩ := (inferInstance : Nonempty (Ideal.primesOver v (𝓞 D)))
  have : w.val.IsPrime := w.property.1
  have : w.val.LiesOver v := w.property.2
  have : w.val.LiesOver (markedPlace (ι.comp (algebraMap F L))) :=
    Ideal.LiesOver.trans w.val v _
  obtain ⟨σ,hσ,hw⟩ := twist_place_representative (F := F) ι w.val
  have hover : w.val.LiesOver (markedPlace (σ.comp (algebraMap M L))) := by
    rw [← hw]
    exact markedPlace_above _ _ (fun x => by simp only [RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply M D L])
  exact ⟨σ,hσ,(Ideal.over_def w.val _).trans (Ideal.over_def w.val v).symm⟩

omit [IsGalois F M] in
theorem twist_place_representatives (ι : L →+* C)
    (hv : markedPlace (ι.comp (algebraMap F L)) ≠ ⊥) :
    ∃ σ : ↥(primesOverFinset (markedPlace (ι.comp (algebraMap F L))) (𝓞 M)) → L →+* C,
      (∀ v (a : F), σ v (algebraMap F L a) = ι (algebraMap F L a)) ∧
      ∀ v, markedPlace ((σ v).comp (algebraMap M L)) = v.val := by
  have : (markedPlace (ι.comp (algebraMap F L))).IsMaximal :=
    (⟨_,markedPlace_isPrime _,hv⟩ : HeightOneSpectrum (𝓞 F)).isMaximal
  have h (v : ↥(primesOverFinset (markedPlace (ι.comp (algebraMap F L))) (𝓞 M))) :
      ∃ σ : L →+* C, (∀ a : F, σ (algebraMap F L a) = ι (algebraMap F L a)) ∧
        markedPlace (σ.comp (algebraMap M L)) = v.val := by
    have : v.val.IsPrime := ((mem_primesOverFinset_iff hv _).mp v.property).1
    have : v.val.LiesOver (markedPlace (ι.comp (algebraMap F L))) :=
      ((mem_primesOverFinset_iff hv _).mp v.property).2
    exact twist_place_finite (F := F) ι v.val
  choose σ fixed induced using h
  exact ⟨σ,fixed,induced⟩

end Q484.Height
