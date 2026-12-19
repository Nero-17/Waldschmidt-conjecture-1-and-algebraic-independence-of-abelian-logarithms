import Q484.SignedDirection.UnifiedFrob
import Q484.SignedOrders.RowArithmetic
import Q484.SignedOrders.RowFrobenius
import Q484.Signed.SelmerContinuousInputs
namespace Q484.Signed
open scoped PowerSeries.WithPiTopology
local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

variable {G M H J : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup H] [AddCommGroup J] {p : ℕ} [Fact p.Prime] [Module (PowerSeries ℤ_[p]) J]
    (N : Subgroup G) [N.Normal] (A : AddSubgroup (N → M))
    (locInf : (N → M) → H)
    (tate : J →+ H →+ AddCircle (1 : ℚ))
    (col : Fin 2 → J →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (hloc : ∀ a b, a ∈ signedCocycles N M → b ∈ signedCocycles N M →
      locInf (a + b) = locInf a + locInf b)
    (γ : G) (u : (PowerSeries ℤ_[p])ˣ)
    (cov : ∀ b : N → M, b ∈ signedCocycles N M →
      ∀ j : J, tate j (locInf (fun n : N => γ • b (signedConj N γ n))) =
        tate (u.val • j) (locInf b))


set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
    (a : ℤ) (hp : 2 < p) (ha : (p : ℤ) ∣ a)
    (hz : ∀ m, locInf (signedCoboundary N M m) = 0)
    (σ : ∀ i, ↥(selmerSignedGroup (cyclotomicAway N A) locInf tate (col i) hloc) ≃+
      ↥(selmerSignedGroup (cyclotomicAway N A) locInf tate (col i) hloc))
    [∀ i, Module (PowerSeries ℤ_[p]) (KummerChar (selmerSignedGroup (cyclotomicAway N A) locInf tate (col i) hloc))]
    (ξ : Fin 2 → PowerSeries ℤ_[p]) (Sha : Type*) [Nonempty Sha]

def signedRowContinuousDirection : Prop :=
    let away := cyclotomicAway N A
    let B := fun j => selmerSignedGroup away locInf tate (col j) hloc
    ∀ (hr : 0 < Module.finrank ℤ Wq.Point) [Module (PowerSeries ℤ_[p]) (KummerChar (selmerStrictGroup away locInf hloc))]
    (perfect : Function.Surjective tate)
    (_ : u.val * (PowerSeries.X + 1) = 1)
    (_ : continuousTateAction p tate)
    (_ : continuousDualAction p (selmerStrictGroup away locInf hloc) (cyclotomicConj N M γ))
    (_ : ∀ i, continuousDualAction p (B i) (cyclotomicConj N M γ)),
    signedRowDirectionFrob Wq p a J col away locInf hloc tate hz σ ξ Sha hp ha perfect hr

include cov in
theorem signedRowContinuousDirection.intro
    (eq : ∀ i b, (σ i b).val = cyclotomicConj N M γ b.val)
    (run : (∀ i (χ : KummerChar (selmerSignedGroup (cyclotomicAway N A) locInf tate (col i) hloc)) b,
      ((PowerSeries.X : PowerSeries ℤ_[p]) • χ) (σ i b) + χ (σ i b) = χ b) →
      signedArithmetic Wq p a J col (cyclotomicAway N A) locInf hloc tate hz σ ξ Sha) :
    signedRowContinuousDirection N A locInf tate col hloc γ u Wq a hp ha hz σ ξ Sha := by
  unfold signedRowContinuousDirection
  intro away B hr _ perfect hu contT hs hb
  refine signedRowDirection.frobenius Wq p a J col away locInf hloc tate hz σ ξ Sha hp ha perfect hr ?_
  exact signedRowDirection.of_arithmetic Wq p a J col away locInf hloc tate hz σ ξ Sha hp ha perfect hr
    (run (fun i χ b => (hb i).2 χ b (σ i b) (eq i b)))
    (continuousStrictInputs N A locInf tate col hloc γ u cov perfect hz hu contT hs hb)

#print axioms signedRowContinuousDirection.intro
end Q484.Signed
