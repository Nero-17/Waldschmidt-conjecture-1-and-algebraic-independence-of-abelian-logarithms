import Q484.JointCrystal.ManyNodeTorsionField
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

include d in
theorem manyNodeBounded (D : IntermediateField K L) [FiniteDimensional K D] [Normal K D] :
    ∃ M : IntermediateField K L, FiniteDimensional K M ∧
      ∃ _ : Normal K M, D ≤ M ∧
        Module.finrank K M ≤ Module.finrank K D * N ^ (4 * (Fintype.card σ + 1)) ∧
        ∀ g : L ≃ₐ[K] L, g.restrictNormal M = 1 →
          ∀ i, ∀ x : killedBy N (WeierstrassCurve.Affine.Point ((E i).baseChange L)),
            g • x.val = x.val := by
  classical
  let A := IntermediateField.fixedField (manyNodeLetterAct d N (NeZero.ne N)).ker
  have hb := manyNodeTorsionField d N
  letI : FiniteDimensional K A := hb.1
  letI : Normal K A := hb.2.1
  let M := D ⊔ A
  refine ⟨M,IntermediateField.finiteDimensional_sup D A,?_,le_sup_left,
    (IntermediateField.finrank_sup_le D A).trans (Nat.mul_le_mul_left _ hb.2.2.2),?_⟩
  · dsimp only [M]
    infer_instance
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
