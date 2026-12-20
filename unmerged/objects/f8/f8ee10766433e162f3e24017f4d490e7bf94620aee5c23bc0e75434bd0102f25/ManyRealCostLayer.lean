import Q484.JointCrystal.ManyRealCostSup
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Upper Q484.Stopping
attribute [local instance] primeFact weierstrassAction
noncomputable section
set_option maxHeartbeats 1200000
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (h N : ℕ) (hn : N ≠ 0)

open Q484.Readout

open Q484.Division IntermediateField
variable [NeZero N] [IsGalois K L]

include d in
theorem many_real_cost_layer (D : IntermediateField K L) [FiniteDimensional K D]
    [NumberField D] [IsGalois K D] (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (b : ℕ) (hd : Module.finrank K D ≤ N ^ b)
    (hD : unramifiedOutside K D (S ∪ N.primeFactors))
    (good : ∀ i, ∀ F : IntermediateField K L, ∀ [NumberField F],
      F = IntermediateField.fixedField (markedStabilizer K L N
        (0 : WeierstrassCurve.Affine.Point ((E i).baseChange L))) →
      unramifiedOutside K F (S ∪ N.primeFactors)) :
    ∃ (M : IntermediateField K L) (_ : FiniteDimensional K M) (_ : IsGalois K M)
      (_ : NumberField M) (_ : IsScalarTower ℚ K M),
      D ≤ M ∧ Module.finrank K M ≤ N ^ (b + 4 * (Fintype.card σ + 1)) ∧
      unramifiedOutside K M (S ∪ N.primeFactors) ∧
      (Module.finrank ℚ M : ℝ) + rootDiscr M ≤
        divisionBoundConstant K S * (N : ℝ) ^ (b + 4 * (Fintype.card σ + 1) + 1) ∧
        ∀ g : L ≃ₐ[K] L, g.restrictNormal M = 1 →
          ∀ i, ∀ x : killedBy N (WeierstrassCurve.Affine.Point ((E i).baseChange L)),
            g • x.val = x.val := by
  classical
  let A := IntermediateField.fixedField (manyNodeLetterAct d N (NeZero.ne N)).ker
  have hb := manyNodeTorsionField d N
  letI : FiniteDimensional K A := hb.1
  letI : Normal K A := hb.2.1
  let M := D ⊔ A
  letI : NumberField A := towerNumberField K A
  letI : IsGalois K A := towerGalois K A
  letI : FiniteDimensional K M := IntermediateField.finiteDimensional_sup D A
  letI : Normal K M := by dsimp only [M]; infer_instance
  letI : NumberField M := towerNumberField K M
  letI : IsGalois K M := towerGalois K M
  have hu : unramifiedOutside K M (S ∪ N.primeFactors) :=
    many_real_cost_sup D A _ hD (many_real_cost_torsion d N _ good)
  have degree : Module.finrank K M ≤ N ^ (b + 4 * (Fintype.card σ + 1)) := by
    rw [pow_add]
    exact (IntermediateField.finrank_sup_le D A).trans (Nat.mul_le_mul hd hb.2.2.2)
  refine ⟨M,inferInstance,inferInstance,inferInstance,inferInstance,le_sup_left,degree,hu,
    orbit_division_cost K M S N _ (NeZero.pos N) degree hS hu,?_⟩
  · intro g hg i x
    have ha : g ∈ A.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      let w : M := ⟨z,(show A ≤ M from le_sup_right) hz⟩
      have hw := g.restrictNormal_commutes M w
      rw [hg] at hw
      exact hw.symm
    have he : manyNodeLetterAct d N (NeZero.ne N) g = 1 :=
      MonoidHom.mem_ker.mp (show g ∈ (manyNodeLetterAct d N (NeZero.ne N)).ker from
        hb.2.2.1 ▸ ha)
    let y : ManyNodePoints E L N := Function.update (fun _ _ => 0) i (fun _ => x)
    obtain ⟨v,hv⟩ := (manyNodeDecode d N).surjective y
    have ht := manyNodeDecode_act d N g v i 0
    rw [he,show (1 : CoordinateAut (Letter σ) N) v = v from rfl,hv] at ht
    simp only [y,Function.update_self] at ht
    exact congrArg Subtype.val ht.symm

end
end Q484.JointCrystal

