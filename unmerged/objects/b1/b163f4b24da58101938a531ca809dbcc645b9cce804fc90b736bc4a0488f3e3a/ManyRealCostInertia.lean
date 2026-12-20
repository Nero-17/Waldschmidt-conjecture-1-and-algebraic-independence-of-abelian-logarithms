import Q484.JointCrystal.ManyRealCostFixed
import Q484.CrystalFull.ManyTorsionInertia
import Q484.JointCrystal.ManyRealCostIntegral
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.Division IntermediateField
open IsLocalRing NumberField
attribute [local instance] weierstrassAction
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [DecidableEq L] [IsGalois K L] [IsAlgClosed L]

theorem many_real_cost_inertia (E : WeierstrassCurve K) [E.IsElliptic]
    (loc : ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
      (w : Ideal (𝓞 F)) [w.IsMaximal],
      ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsIntegrallyClosed O)
        (_ : IsLocalRing O) (_ : Algebra (𝓞 F) O) (_ : Algebra O F)
        (_ : IsScalarTower (𝓞 F) O F) (_ : IsFractionRing O F) (_ : IsLocalization.AtPrime O w),
        (∀ x ∈ w, residue O (algebraMap (𝓞 F) O x) = 0) ∧
        ∀ (W : WeierstrassCurve O) (N : ℕ), (N : 𝓞 F) ∉ w →
          ∀ P : (W.map (algebraMap O F)).toAffine.Point, P ≠ 0 → N • P = 0 →
          ∃ a : O, algebraMap O F a = Q484.Crystal.affineCoords _ P false) :
    ∃ T : Finset ℕ, (∀ p ∈ T, Nat.Prime p) ∧
      ∀ N : ℕ, 0 < N → ∀ F : IntermediateField K L, ∀ [NumberField F],
      F = IntermediateField.fixedField (markedStabilizer K L N (0 : (E.baseChange L).toAffine.Point)) →
      unramifiedOutside K F (T ∪ N.primeFactors) := by
  classical
  let a : Fin 6 → K := ![E.a₁,E.a₂,E.a₃,E.a₄,E.a₆,E.Δ⁻¹]
  choose S hs h using fun i => many_real_cost_integral (L := L) (a i)
  refine ⟨Finset.univ.biUnion S,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact hs i p hi
  intro N hn H _ hH
  let A := markedStabilizer K L N (0 : (E.baseChange L).toAffine.Point)
  letI : A.Normal := markedStabilizer_normal (fun _ => by simp)
  have normal : Normal K H := by
    rw [hH]
    change Normal K (IntermediateField.fixedField A)
    infer_instance
  letI : IsGalois K H := Q484.Upper.towerGalois K H
  apply unramifiedOutside_of_inertia
  intro l hl hbad v hv hvp w hw hwv σ hσ
  have ht : l ∉ Finset.univ.biUnion S := fun h => hbad (Finset.mem_union_left _ h)
  have nunit := natCast_notMem_above hn hl (fun h => hbad (Finset.mem_union_right _ h)) v hvp w hwv
  obtain ⟨O,_,_,_,_,_,_,_,_,_,hr,integral⟩ := loc H w
  have hchar : CharP (ResidueField O) l := by
    apply (CharP.charP_iff_prime_eq_zero hl).mpr
    have h₁ : (l : ℤ) ∈ Ideal.span {(l : ℤ)} := Ideal.subset_span rfl
    rw [hvp.1] at h₁
    change algebraMap ℤ (𝓞 K) (l : ℤ) ∈ v at h₁
    rw [hwv.1] at h₁
    change algebraMap (𝓞 K) (𝓞 H) (algebraMap ℤ (𝓞 K) (l : ℤ)) ∈ w at h₁
    simpa using hr _ h₁
  let base := (algebraMap (𝓞 H) O).comp (algebraMap (𝓞 K) (𝓞 H))
  have compat : ∀ z : 𝓞 K, algebraMap O H (base z) = algebraMap K H (z : K) := by
    intro z
    rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply]
    rfl
  choose t tt using fun i => h i l hl
    (fun hi => ht (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩)) H O base compat
  let W : WeierstrassCurve O := ⟨t 0,t 1,t 2,t 3,t 4⟩
  have hw : W.map (algebraMap O H) = E.baseChange H := by
    change WeierstrassCurve.mk _ _ _ _ _ = WeierstrassCurve.mk _ _ _ _ _
    rw [WeierstrassCurve.mk.injEq]; exact ⟨tt 0,tt 1,tt 2,tt 3,tt 4⟩
  have he : W.Δ * t 5 = 1 := by
    apply IsFractionRing.injective O H
    rw [map_mul,← WeierstrassCurve.map_Δ,hw,tt,map_one]
    change (E.map (algebraMap K H)).Δ * algebraMap K H E.Δ⁻¹ = 1
    rw [WeierstrassCurve.map_Δ,← map_mul,mul_inv_cancel₀ E.isUnit_Δ.ne_zero,map_one]
  letI : W.IsElliptic := ⟨⟨⟨W.Δ,t 5,he,(mul_comm _ _).trans he⟩,rfl⟩⟩
  letI : (W.map (residue O)).IsElliptic := ⟨by rw [WeierstrassCurve.map_Δ]; exact W.isUnit_Δ.map _⟩
  apply many_real_cost_descend E.toAffine N H hH σ
  exact fun P hP => many_real_cost_fixed (residue O) W N (integral W N nunit)
    E.toAffine (congrArg WeierstrassCurve.toAffine hw.symm) σ
    (manyTorsionInertia w σ hσ (residue O) hr) P hP
end Q484.JointCrystal
