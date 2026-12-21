import JDTreeSigma
import Q484.Curve.PositivePoints

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

theorem tree_dim_one_nontrivial (Y : AbelianVariety k)
    (dim : topologicalKrullDim Y.variety.left = 1) : Nontrivial Y.points :=
  positive_krull_points Y (by rw [dim]; exact zero_lt_one)

theorem tree_sigma_positive (Y : AbelianVariety k) [Algebra k ℂ]
    (dim : topologicalKrullDim Y.variety.left = 1)
    {d : ℕ} (basis : Basis (Fin d) k (lieSpace Y.variety Y.origin))
    (E : SigmaExponential Y basis) : 0 < d := by
  letI := tree_dim_one_nontrivial Y dim
  obtain ⟨x, hx⟩ := exists_ne (0 : Y.points)
  obtain ⟨v, hv⟩ := E.surj (Y.extend ℂ x)
  by_contra hd
  have hz : v = 0 := by
    funext j
    exact False.elim (hd (Nat.zero_lt_of_lt j.isLt))
  rw [hz, map_zero] at hv
  exact hx (Y.extend_injective ℂ (hv.symm.trans (map_zero (Y.extend ℂ)).symm))

variable [Algebra.IsAlgebraic ℚ k]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K]
variable (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)

theorem sectionTwelveBoundaryOneSigmaPositive (A H Y : AbelianVariety k) (f : C ⟶ A.variety)
    (i : H.variety ⟶ A.variety) [IsMonHom i]
    (π : A.variety ⟶ Y.variety) [IsMonHom π] [LocallyOfFiniteType π.left] [Surjective π.left]
    (pb : IsPullback i.left H.variety.hom π.left Y.origin.left)
    (dim : topologicalKrullDim Y.variety.left = 1)
    (gen : Dense (AddSubgroup.closure (Set.range fun z : Pts × Pts =>
      stollCurvePoints C A f z.1 - stollCurvePoints C A f z.2) : Set A.points))
    {n : ℕ} (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (Γ : AddSubgroup A.points) (L : A.points →+ (Fin n → K)) (hn : A.normalizedLog p chart L)
    (milne : Y.MilneFiniteFlat) [Algebra k ℂ]
    {d : ℕ} (basis : Basis (Fin d) k (lieSpace Y.variety Y.origin))
    (E : SigmaExponential Y basis)
    (inside : ∀ v ∈ subgroupLie H A i chart,
      algebraMap k K ∘ v ∈ Submodule.span K (L '' (Γ : Set A.points))) :
    let q := mapPoints A Y π
    let e := stollCurvePoints C A f
    Function.Surjective (q ∘ e) ∧
    (∀ x m, 0 < (m : ℕ) → m • q (e x) = 0 → x ∈ commonZeros Γ e L K) ∧
    (commonZeros Γ e L K).Infinite := by
  exact sectionTwelveBoundaryOneSigma C A H Y f i π pb dim gen chart good p Γ L hn
    milne basis E (tree_sigma_positive Y dim basis E) inside

end Q484.Curve
