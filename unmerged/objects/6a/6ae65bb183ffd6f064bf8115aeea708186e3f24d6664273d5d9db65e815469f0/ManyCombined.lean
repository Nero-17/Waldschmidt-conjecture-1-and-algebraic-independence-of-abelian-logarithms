import Q484.CrystalFull.ManyReduction
import Q484.CrystalFull.ManyNode
import Q484.CrystalFull.ManyRows
import Q484.Scales.Negligible
import Q484.Height.PoolCofinite
namespace Q484.CrystalFull
open Q484.JointCrystal Q484.Height
open Q484.General
open Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter Finset
open scoped Classical

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem tate_reduction_of_models {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {e : (Words ι m)} {x : (Words ι m) → ℂ} {initial : Set ((Words ι m) → ℤ)} {k p b d : ℕ}
    {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} [inst : ∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e x initial k p b d r (j r) (q r) (P r))
    (tests : Finset (Fin 5 → ℤ)) {good : Nat.Primes → Prop} (hg : ∀ᶠ l in cofinite, good l) (hd : d = Fintype.card (Words ι m))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ᶠ r in atTop, let y := window b r (j r); P r ⊆ primeWindowSet y ∧
      δ * ((primeWindowSet y).card : ℝ) ≤ ((P r).card : ℝ))
    (hb : 0 < b) (a : ℝ) (ha : 1 / (b : ℝ) ≤ a)
    {K : Type} [Field K] [NumberField K]
    {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    :
    let F := fun r => Q484.General.stageSystem x initial d (level b d) (cutoff b) r (j r)
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∀ (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) ((Words ι m) → ZMod l.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (h : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l))
      , (∀ᶠ r in atTop, letI := poolFintype betti m (P r); ∀ z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l,
          Nonempty (FiniteNodeLift K e (P r) (F r) (B r) (h r) (Q484.Scales.count b r (j r))
            (window b r (j r)) z ((degree b r (j r) : ℝ)^(-a)) (poolAction betti m (P r)))) →
      ∀ᶠ r in atTop, Nonempty (ReductionWindow betti good m (equationSpace ℂ (F r)) tests) := by
  intro F W B _ h models
  refine tate_reduction_selected sel tests hg hd hδ hδ1 hp hb a ha betti
    (Module.finrank ℚ K : ℝ) B h ?_
  have hw := window_top_stages hb (sel.mono fun _ hr => hr.stage)
  filter_upwards [models,hp,hw.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
    with r model hpr hy hr
  letI := poolFintype betti m (P r)
  intro z
  obtain ⟨cert⟩ := model z
  exact finite_node_bound K e (P r) (F r) (B r) (h r) (Q484.Scales.count b r (j r))
    (window b r (j r)) z ((degree b r (j r) : ℝ)^(-a)) (poolAction betti m (P r))
    (pow_pos hr _) hy (fun _ hl => (primeWindow_mem (hpr.1 hl)).1.le) cert
end Q484.CrystalFull
