import Q484.JointCrystal.ManyNodeLayer
import Q484.Signed.GaloisPoint

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Filter Topology IntermediateField
attribute [local instance] weierstrassAction
variable {σ : Type} [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (N : ℕ) [NeZero N] [Normal K L]

include d in
theorem manyNodeField_exists (D : IntermediateField K L) [FiniteDimensional K D] :
    ∃ M : IntermediateField K L, FiniteDimensional K M ∧
      ∃ _ : Normal K M, D ≤ M ∧
        ∀ g : L ≃ₐ[K] L, g.restrictNormal M = 1 →
          ∀ i, ∀ x : killedBy N (WeierstrassCurve.Affine.Point ((E i).baseChange L)),
            g • x.val = x.val := by
  classical
  have ho : ∀ᶠ g : L ≃ₐ[K] L in 𝓝 1, ∀ i,
      ∀ x : killedBy N (WeierstrassCurve.Affine.Point ((E i).baseChange L)),
        g • x.val = x.val := by
    apply eventually_all.mpr
    intro i
    letI := Fintype.ofEquiv (ZMod N × ZMod N) ((d i).basis N (NeZero.ne N)).symm.toEquiv
    apply eventually_all.mpr
    intro x
    exact (Q484.Signed.galoisPointStabilizer (E i) L x.val).mem_nhds (Subgroup.one_mem _)
  obtain ⟨T,hT,ht⟩ := (krullTopology_mem_nhds_one_iff K L _).mp ho
  let M := normalClosure K ↥(D ⊔ T : IntermediateField K L) L
  have hle : D ⊔ T ≤ M := le_normalClosure _
  refine ⟨M,inferInstance,inferInstance,le_sup_left.trans hle,?_⟩
  intro g hg
  apply ht
  change g ∈ T.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have htm : T ≤ M := le_sup_right.trans hle
  let u : M := ⟨x,htm hx⟩
  have he := g.restrictNormal_commutes M u
  rw [hg] at he
  exact he.symm

end Q484.JointCrystal
