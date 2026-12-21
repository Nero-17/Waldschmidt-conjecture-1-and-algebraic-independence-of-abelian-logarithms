import Q484.JointCrystal.ManyNodeDescent
import Q484.JointCrystal.ManyNodeStage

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

variable [Normal K L] (M : Type) [Field M] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L] [IsGalois K M] [NeZero N]
  (fixed : ∀ g : L ≃ₐ[K] L, g.restrictNormal M = 1 →
      ∀ i, ∀ x : killedBy N (WeierstrassCurve.Affine.Point ((E i).baseChange L)),
        g • x.val = x.val)

def manyNodeLayerAct (h : ℕ) : (M ≃ₐ[K] M) →* CoordinateAut (Words σ h) N :=
  (manyNodeFiniteAct_descend d h N (NeZero.ne _) M fixed).exists.choose

theorem manyNodeLayerAct_spec (g : L ≃ₐ[K] L) :
    manyNodeLayerAct d N M fixed h (g.restrictNormal M) = manyNodeFiniteAct d h N (NeZero.ne _) g :=
  (manyNodeFiniteAct_descend d h N (NeZero.ne _) M fixed).exists.choose_spec g

theorem manyNodeLayer_stage [NumberField M] [IsScalarTower ℚ K M] [FiniteDimensional K M]
    [Fintype (M ≃ₐ[K] M)] (hq : q ∣ N) (hdv : ∀ p : ↥pool, p.val ∣ N)
    (cert : ∀ z : ∀ p : ↥pool, comp p →ₗ[ZMod p.val] reducedEquationLattice p.val eqns,
      Nonempty (NodeOrbitData e pool hq hdv eqns comp hc (manyNodeLayerAct d N M fixed h)
        r y z threshold)) :
    Nonempty (ManyNodeStage d e pool eqns comp hc r y threshold N q) := by
  refine ⟨{ M := M, hq := hq, hdv := hdv, models := ?_ }⟩
  intro z
  refine ⟨manyNodeLayerAct d N M fixed h,?_,cert z⟩
  intro g p
  exact manyNodeFiniteAct_agree d h N (NeZero.ne _) M _
    (manyNodeLayerAct_spec d N M fixed) ⟨p.val,(inst p).out⟩ (hdv p) g

end
end Q484.JointCrystal
