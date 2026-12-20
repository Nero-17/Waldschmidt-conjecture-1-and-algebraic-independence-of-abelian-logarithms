import Q484.Upper.Tower
import Q484.JointCrystal.ManyNodeBounded
import Q484.JointCrystal.ManyNodeSimultaneous

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Main Q484.Scales Q484.Stopping Q484.Upper
open scoped Classical
attribute [local instance] primeFact weierstrassAction
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  {h : ℕ} (e : Words σ h) (pool : Finset ℕ) [inst : ∀ p : ↥pool, Fact p.val.Prime]
  (eqns : Set (Words σ h → ℤ))
  (comp : ∀ p : ↥pool, Submodule (ZMod p.val) (Words σ h → ZMod p.val))
  (hc : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val eqns) (comp p))
  (r y : ℕ) (threshold : ℝ) (N q : ℕ)

theorem manyNodeSampled [IsGalois K L] [NeZero N]
    (D : IntermediateField K L) [FiniteDimensional K D] [Normal K D]
    (hq : q ∣ N) (hdv : ∀ p : ↥pool, p.val ∣ N) :
    ∃ (M : IntermediateField K L) (_ : FiniteDimensional K M) (_ : IsGalois K M)
      (_ : NumberField M) (_ : IsScalarTower ℚ K M) (_ : Fintype (M ≃ₐ[K] M)),
      D ≤ M ∧ Module.finrank K M ≤ Module.finrank K D * N ^ (4 * (Fintype.card σ + 1)) ∧ ∃ act : (M ≃ₐ[K] M) →* CoordinateAut (Words σ h) N,
      (∀ g : L ≃ₐ[K] L, act (g.restrictNormal M) = manyNodeFiniteAct d h N (NeZero.ne _) g) ∧
      (∀ (g : L ≃ₐ[K] L) p, reduceRepresentation (hdv p) act (g.restrictNormal M) =
        poolGalois d h pool g p) ∧
      (∀ z : ∀ p : ↥pool, comp p →ₗ[ZMod p.val] reducedEquationLattice p.val eqns,
        let S := samplingSubgroup e pool hq hdv (fun p => pulledGraph (hc p) (z p))
        (Finset.univ.image (fun g : M ≃ₐ[K] M =>
          S.map (act g).toAddEquiv.toAddMonoidHom)).card ≤ N ^ (4 * (Fintype.card σ + 1))) ∧
      ((∀ z : ∀ p : ↥pool, comp p →ₗ[ZMod p.val] reducedEquationLattice p.val eqns,
        Nonempty (NodeOrbitData e pool hq hdv eqns comp hc act r y z threshold)) →
        Nonempty (ManyNodeStage d e pool eqns comp hc r y threshold N q)) := by
  obtain ⟨M,fd,gal,le,deg,fixed⟩ := manyNodeBounded d N D
  letI : IsGalois K M := towerGalois K M
  letI : NumberField M := towerNumberField K M
  letI : Fintype (M ≃ₐ[K] M) := Fintype.ofFinite _
  refine ⟨M,fd,inferInstance,inferInstance,inferInstance,inferInstance,le,deg,
    manyNodeLayerAct d N M fixed h,manyNodeLayerAct_spec d N M fixed,?_,?_,?_⟩
  · intro g p
    exact manyNodeFiniteAct_agree d h N (NeZero.ne _) M _
      (manyNodeLayerAct_spec d N M fixed) ⟨p.val,(inst p).out⟩ (hdv p) g
  · intro z S
    exact manyNodeSubgroupOrbit d h N M fixed S
  · exact manyNodeLayer_stage d e pool eqns comp hc r y threshold N q M fixed hq hdv

end
end Q484.JointCrystal

