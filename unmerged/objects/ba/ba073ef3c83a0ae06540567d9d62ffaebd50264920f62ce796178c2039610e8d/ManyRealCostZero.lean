import Q484.JointCrystal.ManyRealCostEtale
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal Q484.Height Q484.Division IntermediateField
open IsLocalRing WeierstrassCurve.Affine NumberField
attribute [local instance] weierstrassAction
set_option maxHeartbeats 1600000
variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [DecidableEq L] [IsGalois K L] [IsAlgClosed L]

theorem many_real_cost_zero (E : WeierstrassCurve.Affine K) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p)
    (models : ∀ l : ℕ, l.Prime → l ∉ S → ∀ N : ℕ, 0 < N →
      ∀ (H : IntermediateField K L) (O : Type) [CommRing O] [IsDomain O]
        [IsDiscreteValuationRing O] [HenselianLocalRing O] [IsAlgClosed (ResidueField O)]
        [CharP (ResidueField O) l] [Algebra O H] [IsFractionRing O H]
        (base : 𝓞 K →+* O), (∀ x : 𝓞 K, algebraMap O H (base x) = algebraMap K H (x : K)) →
        IsUnit (N : O) → ∃ W : WeierstrassCurve O,
        (W.map ((algebraMap H L).comp (algebraMap O H))).toAffine = E.baseChange L ∧
          JetModelEtaleTorsion W N) :
    ∃ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) ∧
      ∀ N : ℕ, 0 < N → ∀ F : IntermediateField K L, ∀ [NumberField F],
      F = IntermediateField.fixedField (markedStabilizer K L N (0 : (E.baseChange L).Point)) →
      unramifiedOutside K F (T ∪ N.primeFactors) := by
  obtain ⟨B,hB,baseGood⟩ := exists_base_bad_set K
  refine ⟨S ∪ B,fun p hp => (Finset.mem_union.mp hp).elim (hS p) (hB p),?_⟩
  intro N hN F _ he l hl ht v hv hvp w hw hwv
  let A := markedStabilizer K L N (0 : (E.baseChange L).Point)
  letI : A.Normal := markedStabilizer_normal (fun _ => by simp)
  have normal : Normal K F := by
    rw [he]
    change Normal K (IntermediateField.fixedField A)
    infer_instance
  letI : IsGalois K F := Q484.Upper.towerGalois K F
  have hs : l ∉ S := fun h => ht (by simp [h])
  have hb : l ∉ B := fun h => ht (by simp [h])
  letI := baseGood l hl hb v
  obtain ⟨H,O,_,_,_,_,_,_,_,_,base,compat,eq⟩ := strict_base K L l hl v
  have hu : IsUnit (N : O) := by
    by_contra h
    have hn := (residue_eq_zero_iff (R := O) (x := (N : O))).mpr h
    rw [map_natCast, CharP.cast_eq_zero_iff (ResidueField O) l] at hn
    exact ht (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hl,hn,hN.ne'⟩))
  obtain ⟨W,hW,et⟩ := models l hl hs N hN H O base compat hu
  have incl : F ≤ H := he ▸ many_real_cost_etale E N H W hW et
  obtain ⟨_,place,uniform⟩ := dvr_fibre_arithmetic hl v hvp base eq
  exact local_index (inclusion incl) v w base compat place uniform

end Q484.JointCrystal
