import Q484.JointCrystal.ManyNodeBounded
import Q484.JointCrystal.ManyRealCostUnramified
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Upper Q484.Stopping Q484.Division
attribute [local instance] weierstrassAction
set_option maxHeartbeats 1400000
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (N : ℕ) [NeZero N] [IsGalois K L]

theorem many_real_cost_torsion (T : Finset ℕ)
    (good : ∀ i, ∀ D : IntermediateField K L, ∀ [NumberField D],
      D = IntermediateField.fixedField (markedStabilizer K L N
        (0 : WeierstrassCurve.Affine.Point ((E i).baseChange L))) →
      unramifiedOutside K D T) :
    let A := IntermediateField.fixedField (manyNodeLetterAct d N (NeZero.ne N)).ker
    ∀ [NumberField A] [IsGalois K A], unramifiedOutside K A T := by
  classical
  intro A _ _
  have hb := manyNodeTorsionField d N
  letI : FiniteDimensional K A := hb.1
  apply unramifiedOutside_of_inertia
  intro q hq hs v hv hvq w hw hwv τ hτ y
  have hfix : τ.liftNormal L ∈ A.fixingSubgroup := by
    rw [show A.fixingSubgroup = _ from hb.2.2.1]
    apply MonoidHom.mem_ker.mpr
    apply manyNodeLetterAct_fixed
    intro i x
    let H := markedStabilizer K L N (0 : WeierstrassCurve.Affine.Point ((E i).baseChange L))
    letI : H.Normal := markedStabilizer_normal (fun _ => by simp)
    have sub : A.fixingSubgroup ≤ H := by
      intro g hg
      have he : manyNodeLetterAct d N (NeZero.ne N) g = 1 :=
        MonoidHom.mem_ker.mp (show g ∈ (manyNodeLetterAct d N (NeZero.ne N)).ker from
          hb.2.2.1 ▸ hg)
      apply mem_markedStabilizer.mpr
      intro z hz
      let u : killedBy N (WeierstrassCurve.Affine.Point ((E i).baseChange L)) :=
        ⟨z, by change N • z = 0; simpa using hz⟩
      let p : ManyNodePoints E L N := Function.update (fun _ _ => 0) i (fun _ => u)
      obtain ⟨a,ha⟩ := (manyNodeDecode d N).surjective p
      have ht := manyNodeDecode_act d N g a i 0
      rw [he,show (1 : CoordinateAut (Letter σ) N) a = a from rfl,ha] at ht
      simp only [p,Function.update_self] at ht
      exact congrArg Subtype.val ht.symm
    let D := IntermediateField.fixedField H
    obtain ⟨hf,hn,hker⟩ := fixedField_of_contains H A sub
    letI : FiniteDimensional K D := hf
    letI : Normal K D := hn
    letI : NumberField D := towerNumberField K D
    letI : IsGalois K D := towerGalois K D
    have incl : D ≤ A := by
      intro z hz
      rw [← InfiniteGalois.fixedField_fixingSubgroup A, IntermediateField.mem_fixedField_iff]
      exact fun g hg => (IntermediateField.mem_fixedField_iff H z).mp hz g (sub hg)
    have hm : τ.liftNormal L ∈ H := by
      rw [← hker]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
        (lift_fixes_unramified D A incl T (good i D rfl) q hq hs v hv hvq w hw hwv τ hτ)
    exact mem_markedStabilizer.mp hm x.val (by rw [smul_zero]; exact x.property)
  apply (algebraMap A L).injective
  rw [← AlgEquiv.liftNormal_commutes]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hfix _ y.property

end Q484.JointCrystal

