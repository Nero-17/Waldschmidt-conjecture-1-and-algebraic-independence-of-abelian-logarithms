import Q484.JointCrystal.Entry75JinEtale
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Division Q484.Geometry Q484.Readout
set_option maxHeartbeats 2500000
variable {K Ω : Type} [Field K] [Field Ω] [NumberField K] [Algebra K Ω]
  [IsAlgClosed Ω] [IsGalois K Ω] (A : AbelianVariety K)

theorem entry75JinGalois (P : A.points) (n : ℕ) (D : IntermediateField K Ω)
    (hD : D = IntermediateField.adjoin K (fiberCoordinates A.variety n (A.extend Ω P))) :
    IsGalois K D := by
  by_cases h : ∃ Q : fieldRows A.variety Ω, n • Q = A.extend Ω P
  · obtain ⟨Q,hQ⟩ := h
    have hinv (τ : Ω ≃ₐ[K] Ω) : τ • (n • Q) = n • Q := by
      rw [hQ]
      exact smul_extendPoints τ P
    letI := markedStabilizer_normal hinv
    rw [hD,← hQ,← markedField_eq_adjoin]
    infer_instance
  · have hz : fiberCoordinates A.variety n (A.extend Ω P) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨Q,hQ,_⟩
      exact h ⟨Q,hQ⟩
    rw [hD,hz,IntermediateField.adjoin_empty]
    infer_instance

def jinOpenValues (D : IntermediateField K Ω) [NumberField D] (w : Ideal (𝓞 D)) [w.IsMaximal] :
    Set Ω :=
  {z | ∃ i : Localization.AtPrime w →+* D,
    (∀ a : 𝓞 D, i (algebraMap (𝓞 D) (Localization.AtPrime w) a) = (a : D)) ∧
    ∃ x, jinChartValue K w x ∧ algebraMap D Ω (i x) = z}

theorem entry75JinNormalize
    (charts : ∀ (U : (Spec (.of (𝓞 K))).Opens), GoodModel A U →
      ∀ P : A.points, ∀ n : ℕ, 0 < n →
      ∀ D : IntermediateField K Ω, ∀ [NumberField D],
      D = IntermediateField.adjoin K (fiberCoordinates A.variety n (A.extend Ω P)) →
      ∀ (v : Ideal (𝓞 K)) [hv : v.IsMaximal],
        (⟨v, inferInstance⟩ : PrimeSpectrum (𝓞 K)) ∈ basePrimes U → (n : 𝓞 K) ∉ v →
        ∀ (w : Ideal (𝓞 D)) [w.IsMaximal] [w.LiesOver v],
          fiberCoordinates A.variety n (A.extend Ω P) ⊆
            (IntermediateField.adjoin K (jinOpenValues D w) : Set Ω)) :
    milneNormalization Ω A := by
  intro U M P n hn D _ hD v _ hv hnv w _ _
  have hgen := charts U M P n hn D hD v hv hnv w
  letI := entry75JinGalois A P n D hD
  apply entry75JinIndex v w
  apply ramificationIdx_one_of_inertia K D v w
  intro σ hσ
  obtain ⟨ρ,he,hr⟩ := entry75JinLift w σ hσ
  let H := Subgroup.zpowers (σ.liftNormal Ω)
  have heq : D ≤ IntermediateField.fixedField H := by
    refine le_trans (hD.le.trans (IntermediateField.adjoin_le_iff.mpr hgen)) ?_
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,hi,x,hx,rfl⟩
    have eq : σ.toAlgHom.toRingHom.comp i = i.comp ρ.toRingHom := by
      apply IsLocalization.ringHom_ext w.primeCompl
      apply RingHom.ext
      intro a
      change σ (i (algebraMap (𝓞 D) (Localization.AtPrime w) a)) =
        i (ρ (algebraMap (𝓞 D) (Localization.AtPrime w) a))
      rw [he,hi,hi]
      rfl
    have fixx : ρ x = x := by
      obtain ⟨S,_,_,_,_,f,z,rfl⟩ := hx
      exact DFunLike.congr_fun (entry75JinSep (ρ.comp f) f _ (fun z => hr (f z))) z
    have fixi : σ (i x) = i x := (DFunLike.congr_fun eq x).trans (congrArg i fixx)
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    intro τ ht
    have sub : H ≤ MulAction.stabilizer (Ω ≃ₐ[K] Ω) (algebraMap D Ω (i x)) := by
      apply Subgroup.zpowers_le.mpr
      change σ.liftNormal Ω (algebraMap D Ω (i x)) = _
      rw [AlgEquiv.liftNormal_commutes,fixi]
    exact sub ht
  intro y
  apply (algebraMap D Ω).injective
  rw [← AlgEquiv.liftNormal_commutes]
  exact (IntermediateField.mem_fixedField_iff _ _).mp (heq y.property) _ (Subgroup.mem_zpowers _)

#print axioms entry75JinGalois
#print axioms entry75JinNormalize
end Q484.JointCrystal
