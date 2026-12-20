import Q484.JointCrystal.ManyNodeBounded
import Q484.JointCrystal.ManyRealCostUnramified
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Upper Q484.Stopping
attribute [local instance] primeFact weierstrassAction
noncomputable section
set_option maxHeartbeats 1200000
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (h N : ℕ) (hn : N ≠ 0)

open Q484.Readout

open Q484.Division IntermediateField
variable [NeZero N] [IsGalois K L]

variable [NumberField K]

theorem manyNodeUnramified (D : IntermediateField K L) [FiniteDimensional K D] [Normal K D]
    [NumberField D] (S : Finset ℕ)
    (base : unramifiedOutside K D (S ∪ N.primeFactors))
    (good : ∀ i, ∀ T : IntermediateField K L, ∀ [NumberField T],
      T = IntermediateField.fixedField (markedStabilizer K L N
          (0 : WeierstrassCurve.Affine.Point ((E i).baseChange L))) →
      unramifiedOutside K T (S ∪ N.primeFactors))
    (M : IntermediateField K L) [NumberField M] [IsGalois K M] [FiniteDimensional K M]
    (eq : M = D ⊔ IntermediateField.fixedField (manyNodeLetterAct d N (NeZero.ne N)).ker) :
    unramifiedOutside K M (S ∪ N.primeFactors) := by
  classical
  letI : IsGalois K D := towerGalois K D
  have hDM : D ≤ M := eq.symm ▸ le_sup_left
  have hfix (g : L ≃ₐ[K] L) (hg : g ∈ M.fixingSubgroup) :
      g ∈ (manyNodeLetterAct d N (NeZero.ne N)).ker := by
    rw [← (manyNodeTorsionField d N).2.2.1,IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply (IntermediateField.mem_fixingSubgroup_iff M g).mp hg
    rw [eq]
    exact (show IntermediateField.fixedField (manyNodeLetterAct d N (NeZero.ne N)).ker ≤ D ⊔ _ from le_sup_right) hx
  apply unramifiedOutside_of_inertia
  intro q hq hs v hv hvq w hw hwv g₀ hσ y
  have hb := lift_fixes_unramified D M hDM _ base q hq hs v hv hvq w hw hwv g₀ hσ
  have ht : g₀.liftNormal L ∈ (manyNodeLetterAct d N (NeZero.ne N)).ker := by
    apply MonoidHom.mem_ker.mpr
    apply manyNodeLetterAct_fixed
    intro i x
    let H := markedStabilizer K L N (0 : WeierstrassCurve.Affine.Point ((E i).baseChange L))
    letI : H.Normal := markedStabilizer_normal (fun g => by rw [smul_zero,smul_zero])
    have sub : M.fixingSubgroup ≤ H := by
      intro g hg
      apply mem_markedStabilizer.mpr
      intro a ha
      rw [smul_zero] at ha
      let z : killedBy N (WeierstrassCurve.Affine.Point ((E i).baseChange L)) := ⟨a,ha⟩
      let p : ManyNodePoints E L N := Function.update (fun _ _ => 0) i (fun _ => z)
      obtain ⟨u,hu⟩ := (manyNodeDecode d N).surjective p
      have h := manyNodeDecode_act d N g u i 0
      rw [MonoidHom.mem_ker.mp (hfix g hg),show (1 : CoordinateAut (Letter σ) N) u = u from rfl,hu] at h
      simp only [p,Function.update_self] at h
      exact congrArg Subtype.val h.symm
    let T := IntermediateField.fixedField H
    obtain ⟨hf,hn,he⟩ := fixedField_of_contains H M sub
    letI : FiniteDimensional K T := hf
    letI : Normal K T := hn
    letI : NumberField T := towerNumberField K T
    letI : IsGalois K T := towerGalois K T
    have hTM : T ≤ M := by
      intro a ha
      rw [← InfiniteGalois.fixedField_fixingSubgroup M,IntermediateField.mem_fixedField_iff]
      exact fun g hg => (IntermediateField.mem_fixedField_iff H a).mp ha g (sub hg)
    have hm : g₀.liftNormal L ∈ H := by
      rw [← he]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
        (lift_fixes_unramified T M hTM _ (good i T rfl) q hq hs v hv hvq w hw hwv g₀ hσ)
    exact mem_markedStabilizer.mp hm x.val (by rw [smul_zero]; exact x.property)
  have hM : g₀.liftNormal L ∈ M.fixingSubgroup := by
    rw [congrArg (fun F : IntermediateField K L => F.fixingSubgroup) eq,IntermediateField.fixingSubgroup_sup]
    exact ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).mpr hb,
      (manyNodeTorsionField d N).2.2.1.symm ▸ ht⟩
  apply (algebraMap M L).injective
  rw [← AlgEquiv.liftNormal_commutes]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hM _ y.property

end
end Q484.JointCrystal
