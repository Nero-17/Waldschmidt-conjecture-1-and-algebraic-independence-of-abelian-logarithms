import Q484.JointCrystal.ManyNodeSubgroupOrbit
import Q484.JointCrystal.ManyNodeField
import Q484.Division.Level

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

theorem manyNodeTorsionField :
    let H := (manyNodeLetterAct d N (NeZero.ne N)).ker
    let A := IntermediateField.fixedField H
    FiniteDimensional K A ∧ Normal K A ∧ A.fixingSubgroup = H ∧
      Module.finrank K A ≤ N ^ (4 * (Fintype.card σ + 1)) := by
  classical
  intro H A
  obtain ⟨T,fd,hn,_,fix⟩ := manyNodeField_exists d N (⊥ : IntermediateField K L)
  have sub : T.fixingSubgroup ≤ H := by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    apply manyNodeLetterAct_fixed
    apply fix
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    exact (g.restrictNormal_commutes T x).symm.trans
      ((IntermediateField.mem_fixingSubgroup_iff T g).mp hg x x.property)
  obtain ⟨hf,hnorm,hker⟩ := fixedField_of_contains H T sub
  letI : FiniteDimensional K A := hf
  letI : Normal K A := hnorm
  refine ⟨hf,hnorm,hker,?_⟩
  let f := fun g : L ≃ₐ[K] L => fun (i : Option σ) (j k : Fin 2) =>
    (d i).finiteMatrix N (NeZero.ne N) g j k
  have hb := finrank_le_card_of_fixedField_encoder A H le_rfl f (by
    intro g t he
    have hm : manyNodeLetterMatrix d N (NeZero.ne N) g =
        manyNodeLetterMatrix d N (NeZero.ne N) t :=
      congrArg (fun a : Option σ → Fin 2 → Fin 2 → ZMod N =>
        leftFamily (fun i => Matrix.of (a i))) he
    have hact : manyNodeLetterAct d N (NeZero.ne N) g =
        manyNodeLetterAct d N (NeZero.ne N) t := by
      apply LinearEquiv.ext
      intro x
      exact congrArg (fun a => Matrix.mulVec a x) hm
    apply MonoidHom.mem_ker.mpr
    rw [map_mul,map_inv,hact,inv_mul_cancel])
  refine hb.trans ?_
  simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    Fintype.card_option,← pow_mul]
  exact le_of_eq (by ring)

end
end Q484.JointCrystal
