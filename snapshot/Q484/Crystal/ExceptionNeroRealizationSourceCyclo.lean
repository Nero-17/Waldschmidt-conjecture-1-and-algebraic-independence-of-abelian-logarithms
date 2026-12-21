import Q484.Division.Milne
import Q484.Division.Level

namespace Q484.Crystal
open Q484.Division
variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]

def neroCycloKernel (n : ℕ) : Subgroup (Ω ≃ₐ[K] Ω) where
  carrier := {σ | ∀ z : Ω, z ^ n = 1 → σ z = z}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro σ τ h g z hz
    change σ (τ z) = z
    rw [g z hz, h z hz]
  inv_mem' := by
    intro σ h z hz
    change σ.symm z = z
    exact σ.symm_apply_eq.mpr (h z hz).symm

instance neroCycloKernel_normal (n : ℕ) : (neroCycloKernel K Ω n).Normal := by
  constructor
  intro σ h τ z hz
  change τ (σ (τ.symm z)) = z
  have ht : (τ.symm z) ^ n = 1 := by rw [← map_pow, hz, map_one]
  rw [h _ ht, AlgEquiv.apply_symm_apply]

variable [NumberField K] [CharZero Ω] [IsAlgClosed Ω] [IsGalois K Ω] {n : ℕ}

theorem neroCycloField (hn : 0 < n) :
    let L := IntermediateField.fixedField (neroCycloKernel K Ω n)
    FiniteDimensional K L ∧ Normal K L ∧ L.fixingSubgroup = neroCycloKernel K Ω n ∧
      Module.finrank K L ≤ n := by
  classical
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hz⟩ := division_primitive_root Ω n
  let F := IntermediateField.adjoin K (↑({ζ} : Finset Ω) : Set Ω)
  letI : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin
    fun z _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral
  have hsub : F.fixingSubgroup ≤ neroCycloKernel K Ω n := by
    intro σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    exact division_fix_roots hz σ (hσ ζ (IntermediateField.subset_adjoin K _ (by simp)))
  obtain ⟨hf, hnormal, he⟩ := fixedField_of_contains _ F hsub
  letI := hf
  letI := hnormal
  refine ⟨hf, hnormal, he, ?_⟩
  have code (σ : Ω ≃ₐ[K] Ω) : ∃ i : Fin n, ζ ^ i.val = σ ζ := by
    obtain ⟨i, hi, ht⟩ := hz.eq_pow_of_pow_eq_one (show (σ ζ) ^ n = 1 by
      rw [← map_pow, hz.pow_eq_one, map_one])
    exact ⟨⟨i, hi⟩, ht⟩
  have bound := finrank_le_card_of_fixedField_encoder
    (IntermediateField.fixedField (neroCycloKernel K Ω n))
    (neroCycloKernel K Ω n) le_rfl (fun σ => (code σ).choose)
    (fun σ τ h => by
      apply division_fix_roots hz
      change τ.symm (σ ζ) = ζ
      exact τ.symm_apply_eq.mpr (by rw [← (code σ).choose_spec, h, (code τ).choose_spec]))
  simpa using bound

theorem neroCycloUnramified (hn : 0 < n) (L : IntermediateField K Ω)
    [NumberField L] [IsGalois K L] [FiniteDimensional K L]
    (he : L = IntermediateField.fixedField (neroCycloKernel K Ω n)) :
    unramifiedOutside K L n.primeFactors := by
  apply unramifiedOutside_of_inertia
  intro q hq hqS v hv hvq w hw hwv σ hσ
  have hz := inertia_fix_nth_roots w (natCast_notMem_above hn hq hqS v hvq w hwv) σ hσ
  have hs : σ.liftNormal Ω ∈ neroCycloKernel K Ω n := by
    intro z h
    have hm : z ∈ L := by
      rw [he]
      exact (IntermediateField.mem_fixedField_iff _ _).mpr fun _ ht => ht z h
    let a : L := ⟨z, hm⟩
    have ha : a ^ n = 1 := by
      apply (algebraMap L Ω).injective
      rw [map_pow, map_one]
      exact h
    change σ.liftNormal Ω (algebraMap L Ω a) = algebraMap L Ω a
    rw [AlgEquiv.liftNormal_commutes, hz a ha]
  intro y
  apply (algebraMap L Ω).injective
  rw [← AlgEquiv.liftNormal_commutes]
  exact (IntermediateField.mem_fixedField_iff (neroCycloKernel K Ω n) (y : Ω)).mp
    (by rw [← he]; exact y.property) _ hs

#print axioms neroCycloField
#print axioms neroCycloUnramified
end Q484.Crystal
