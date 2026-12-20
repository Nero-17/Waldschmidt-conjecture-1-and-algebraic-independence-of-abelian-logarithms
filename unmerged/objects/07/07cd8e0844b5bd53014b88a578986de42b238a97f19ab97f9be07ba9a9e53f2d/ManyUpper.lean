import Q484.CrystalFull.ManyTransfer
namespace Q484.CrystalFull
open Q484.General Q484.Height Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter Finset
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
theorem tate_node_upper {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {e : (Words ι m)} {x : (Words ι m) → ℂ} {initial : Set ((Words ι m) → ℤ)} {k p b d : ℕ}
    {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} [∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e x initial k p b d r (j r) (q r) (P r))
    (sub : ∀ᶠ r in atTop, P r ⊆ primeWindowSet (window b r (j r)))
    (hb : 0 < b) (a : ℝ)
    {K : Type} [Field K] [NumberField K]
    {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    {L : ℕ → Type} [∀ r, Field (L r)] [∀ r, NumberField (L r)]
    [∀ r, Algebra K (L r)] [∀ r, IsScalarTower ℚ K (L r)]
    [∀ r, FiniteDimensional K (L r)] [∀ r, IsGalois K (L r)]
    [∀ r, Fintype (L r ≃ₐ[K] L r)] :
    let F := fun r => Q484.General.stageSystem x initial d (level b d) (cutoff b) r (j r)
    let N := fun r => (sampledIndex (F r) (P r) (q r))^k
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∀ (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) ((Words ι m) → ZMod l.val))
      (h : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l))
      (ρ : ∀ r, ∀ l : ↥(P r), (L r ≃ₐ[K] L r) →*
        (((Words ι m) → ZMod l.val) ≃ₗ[ZMod l.val] ((Words ι m) → ZMod l.val))),
      (∀ᶠ r in atTop, ∃ res : (Ω ≃ₐ[K] Ω) →* (L r ≃ₐ[K] L r),
        Function.Surjective res ∧ ∀ g p, ρ r p (res g) = poolGalois betti m (P r) g p) →
      (∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r)
        (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ∃ σ : (L r ≃ₐ[K] L r) →* CoordinateAut (Words ι m) (N r),
          (∀ l, ρ r l = reduceRepresentation (hdv l) σ) ∧
          Nonempty (NodeOrbitData e (P r) haux hdv (F r) (B r) (h r) σ
            (Q484.Scales.count b r (j r)) (window b r (j r)) z
            ((degree b r (j r) : ℝ)^(-a)))) →
      ∀ᶠ r in atTop, letI := poolFintype betti m (P r); ∀ z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l,
        ((univ.filter (fun g : (poolGalois betti m (P r)).range =>
          complementEvent (W r) (B r) (h r) (poolAction betti m (P r))
            (Q484.Scales.count b r (j r)) g z)).card : ℝ) /
          (univ : Finset (poolGalois betti m (P r)).range).card ≤
            (Module.finrank ℚ K : ℝ) * (degree b r (j r) : ℝ)^(-a) := by
  intro F N W B h ρ descent models

  have hu := dense_node_upper (κ := Words ι m) (e := e) (x := x) (initial := initial) (k := k) (p := p) (d := d) (j := j) (q := q) (P := P) (K := K) (L := L) sel sub hb a B h ρ models
  filter_upwards [hu,descent] with r hr hr'
  obtain ⟨res,onto,agree⟩ := hr'
  letI := poolFintype betti m (P r)
  intro z
  exact (pool_ratio (G := L r ≃ₐ[K] L r) betti m (P r) (ρ r) res onto agree (W r) (B r) (h r)
    (Q484.Scales.count b r (j r)) z).trans_le (hr z)
end Q484.CrystalFull

