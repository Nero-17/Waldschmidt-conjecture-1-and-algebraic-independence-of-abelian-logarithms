import Q484.JointCrystal.ManyNodeModels

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Main Q484.Scales Q484.Stopping Q484.Upper
open scoped Classical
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

structure ManyNodeStage [Normal K L] where
  M : Type
  [fieldM : Field M]
  [nfM : NumberField M]
  [alg : Algebra K M]
  [tower : IsScalarTower ℚ K M]
  [dim : FiniteDimensional K M]
  [gal : IsGalois K M]
  [fin : Fintype (M ≃ₐ[K] M)]
  [emb : Algebra M L]
  [extTower : IsScalarTower K M L]
  [nonzero : NeZero N]
  hq : q ∣ N
  hdv : ∀ p : ↥pool, p.val ∣ N
  models : ∀ z : ∀ p : ↥pool, comp p →ₗ[ZMod p.val] reducedEquationLattice p.val eqns,
    ∃ act : (M ≃ₐ[K] M) →* CoordinateAut (Words σ h) N,
      (∀ (g : L ≃ₐ[K] L) p, reduceRepresentation (hdv p) act (g.restrictNormal M) =
        poolGalois d h pool g p) ∧
      Nonempty (NodeOrbitData e pool hq hdv eqns comp hc act r y z threshold)

theorem manyNode_stage_lift [Normal K L]
    (C : ManyNodeStage d e pool eqns comp hc r y threshold N q) :
    letI := poolFintype d h pool
    ∀ z : ∀ p : ↥pool, comp p →ₗ[ZMod p.val] reducedEquationLattice p.val eqns,
      Nonempty (FiniteNodeLift K e pool eqns comp hc r y z threshold (poolAction d h pool)) := by
  letI := C.fieldM
  letI := C.nfM
  letI := C.alg
  letI := C.tower
  letI := C.dim
  letI := C.gal
  letI := C.fin
  letI := C.emb
  letI := C.extTower
  letI := C.nonzero
  letI := poolFintype d h pool
  intro z
  obtain ⟨act,agree,⟨cert⟩⟩ := C.models z
  exact manyNode_lift d e pool eqns comp hc r y z threshold C.hq C.hdv act
    (AlgEquiv.restrictNormalHom C.M) (AlgEquiv.restrictNormalHom_surjective L) agree cert

end Q484.JointCrystal
