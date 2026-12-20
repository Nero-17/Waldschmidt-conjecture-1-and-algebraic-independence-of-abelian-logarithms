import Q484.CrystalFull.ManyTransfer
namespace Q484.CrystalFull
open Q484.General Q484.Height Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter Finset
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
theorem tate_node_upper {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]
    {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {Ω : Type} [Field Ω] [Algebra F Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {E : Option ι → WeierstrassCurve.Affine F} (betti : ∀ i, CurveBetti (E i) Ω) (e : (Words ι m)) (pool : Finset ℕ)
    [∀ l : ↥pool, Fact l.val.Prime] {modulus aux : ℕ} [NeZero modulus]
    (haux : aux ∣ modulus) (hdv : ∀ l : ↥pool, l.val ∣ modulus)
    (eqns : Set ((Words ι m) → ℤ))
    (comp : ∀ l : ↥pool, Submodule (ZMod l.val) ((Words ι m) → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val eqns) (comp l))
    (act : (K ≃ₐ[F] K) →* CoordinateAut (Words ι m) modulus) (r y : ℕ)
    (z : ∀ l : ↥pool, comp l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns)
    (threshold : ℝ)
    (hr : 0 < r) (hy : 0 < y) (hpool : ∀ l ∈ pool, y ≤ l)
    (res : (Ω ≃ₐ[F] Ω) →* (K ≃ₐ[F] K)) (onto : Function.Surjective res)
    (agree : ∀ g p, reduceRepresentation (hdv p) act (res g) = poolGalois betti m pool g p)
    (cert : NodeOrbitData e pool haux hdv eqns comp hc act r y z threshold) :
    letI := poolFintype betti m pool
    ((univ.filter (fun g : (poolGalois betti m pool).range => complementEvent
      (fun l : ↥pool => reducedEquationLattice l.val eqns) comp hc
      (poolAction betti m pool) r g z)).card : ℝ) /
        (univ : Finset (poolGalois betti m pool).range).card ≤ (Module.finrank ℚ F : ℝ) * threshold := by








  exact (pool_ratio betti m pool (fun l => reduceRepresentation (hdv l) act)
    res onto agree (fun l => reducedEquationLattice l.val eqns) comp hc r z).trans_le
      (NodeOrbitData.upper e pool haux hdv eqns comp hc act r y z threshold hr hy hpool cert)
end Q484.CrystalFull
