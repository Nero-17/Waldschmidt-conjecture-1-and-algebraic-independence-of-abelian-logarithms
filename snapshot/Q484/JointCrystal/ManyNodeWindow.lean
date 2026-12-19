import Q484.CrystalFull.ManyCombined
import Q484.JointCrystal.ManyNodeStage

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General
open Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter Finset
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

structure ManyNodeModels {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {K : Type} [Field K] [NumberField K]
    {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [Normal K Ω]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    (e : Words ι m) (x : Words ι m → ℂ) (initial : Set (Words ι m → ℤ))
    (k b d : ℕ) (j q : ℕ → ℕ) (P : ℕ → Finset ℕ) [∀ r, ∀ l : ↥(P r), Fact l.val.Prime] where
  a : ℝ
  ha : 1 / (b : ℝ) ≤ a
  B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (Words ι m → ZMod l.val)
  [maps : ∀ r, ∀ l : ↥(P r), Fintype (B r l →ₗ[ZMod l.val] reducedEquationLattice l.val
    (stageSystem x initial d (level b d) (cutoff b) r (j r)))]
  h : ∀ r, ∀ l : ↥(P r), IsCompl (reducedEquationLattice l.val
    (stageSystem x initial d (level b d) (cutoff b) r (j r))) (B r l)
  models :
    let F := fun r => stageSystem x initial d (level b d) (cutoff b) r (j r)
    let N := fun r => (Q484.Main.sampledIndex (F r) (P r) (q r))^k
    ∀ᶠ r in atTop, Nonempty (ManyNodeStage betti e (P r) (F r) (B r) (h r)
      (Q484.Scales.count b r (j r)) (window b r (j r))
      ((degree b r (j r) : ℝ)^(-a)) (N r) (q r))

theorem ManyNodeModels.reduction {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {e : (Words ι m)} {x : (Words ι m) → ℂ} {initial : Set ((Words ι m) → ℤ)} {k p b d : ℕ}
    {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} [inst : ∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e x initial k p b d r (j r) (q r) (P r))
    (tests : Finset (Fin 5 → ℤ)) {good : Nat.Primes → Prop} (hg : ∀ᶠ l in cofinite, good l) (hd : d = Fintype.card (Words ι m))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ᶠ r in atTop, let y := window b r (j r); P r ⊆ primeWindowSet y ∧
      δ * ((primeWindowSet y).card : ℝ) ≤ ((P r).card : ℝ))
    (hb : 0 < b)
    {K : Type} [Field K] [NumberField K]
    {Ω : Type} [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ] [Normal K Ω]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    (C : ManyNodeModels betti e x initial k b d j q P) :
    let F := fun r => stageSystem x initial d (level b d) (cutoff b) r (j r)
    ∀ᶠ r in atTop, Nonempty (ReductionWindow betti good m (equationSpace ℂ (F r)) tests) := by
  letI := C.maps
  refine tate_reduction_of_models sel tests hg hd hδ hδ1 hp hb C.a C.ha betti C.B C.h ?_
  filter_upwards [C.models] with r hr
  obtain ⟨M⟩ := hr
  exact manyNode_stage_lift betti e (P r) _ (C.B r) (C.h r) _ _ _ _ _ M

end Q484.JointCrystal
