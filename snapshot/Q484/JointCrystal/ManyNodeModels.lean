import Q484.CrystalFull.ManyTransfer
import Q484.CrystalFull.ManyNode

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
  (r y : ℕ)
  (z : ∀ p : ↥pool, comp p →ₗ[ZMod p.val] reducedEquationLattice p.val eqns)
  (threshold : ℝ)

theorem manyNode_lift {M : Type} [Field M] [NumberField M] [Algebra K M]
    [IsScalarTower ℚ K M] [FiniteDimensional K M] [IsGalois K M] [Fintype (M ≃ₐ[K] M)]
    {N q : ℕ} [NeZero N] (hq : q ∣ N) (hdv : ∀ p : ↥pool, p.val ∣ N)
    (act : (M ≃ₐ[K] M) →* CoordinateAut (Words σ h) N)
    (res : (L ≃ₐ[K] L) →* (M ≃ₐ[K] M)) (onto : Function.Surjective res)
    (agree : ∀ g p, reduceRepresentation (hdv p) act (res g) = poolGalois d h pool g p)
    (cert : NodeOrbitData e pool hq hdv eqns comp hc act r y z threshold) :
    letI := poolFintype d h pool
    Nonempty (FiniteNodeLift K e pool eqns comp hc r y z threshold (poolAction d h pool)) := by
  letI := poolFintype d h pool
  obtain ⟨f,hf,hρ⟩ := pool_quotient d h pool (fun p => reduceRepresentation (hdv p) act)
    res onto agree
  exact ⟨{
    K := M
    modulus := N
    aux := q
    haux := hq
    hdv := hdv
    act := act
    f := f
    onto := hf
    agree := fun g p => hρ p g
    cert := cert }⟩

end Q484.JointCrystal
