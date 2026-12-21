import JBTreeBoundary
import JBTreePoints
import JXTreeTransport
import JXTreeDescent
import Q484.Curve.SigmaExponential
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K]

variable (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)

theorem sectionTwelveBoundaryOneSigma (A H Y : AbelianVariety k) (f : C ⟶ A.variety)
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
    (E : SigmaExponential Y basis) (hd : 0 < d)
    (inside : ∀ v ∈ subgroupLie H A i chart,
      algebraMap k K ∘ v ∈ Submodule.span K (L '' (Γ : Set A.points))) :
    let q := mapPoints A Y π
    let e := stollCurvePoints C A f
    Function.Surjective (q ∘ e) ∧
    (∀ x m, 0 < (m : ℕ) → m • q (e x) = 0 → x ∈ commonZeros Γ e L K) ∧
    (commonZeros Γ e L K).Infinite := by
  refine sectionTwelveBoundaryOneTwoPoint C A H Y f i π pb dim gen chart good p Γ L hn
    milne ?_ inside
  apply (Y.tree_two_kernel_exists_iff Y.tree_points_self).mp
  apply Y.two_origin_descent (F := k) (C := ℂ) milne
  classical
  let j : Fin (2*d) := ⟨0, by omega⟩
  let coord := (E.b.coord j).toAddMonoidHom
  have h : E.exp.ker ≤ (Int.castAddHom ℝ).range.comap coord := by
    rw [E.lattice, AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    change ∃ z : ℤ, (z : ℝ) = E.b.repr (E.b i) j
    by_cases hij : i = j
    · subst i
      exact ⟨1, by simp⟩
    · exact ⟨0, by simp [hij, Ne.symm hij]⟩
  let v := (2 : ℝ)⁻¹ • E.b j
  have hv : (2 : ℕ) • v = E.b j := by
    dsimp only [v]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  refine ⟨E.exp v, ?_, ?_⟩
  · intro he
    obtain ⟨z,hz⟩ := h (AddMonoidHom.mem_ker.mpr he)
    change (z : ℝ) = E.b.repr v j at hz
    have hz' : (z : ℝ) = (2 : ℝ)⁻¹ := by simpa [v] using hz
    have h2 : (2 : ℝ) * (z : ℝ) = 1 := by rw [hz']; norm_num
    have hInt : 2 * z = 1 := by exact_mod_cast h2
    omega
  · rw [← map_nsmul, hv, ← AddMonoidHom.mem_ker, E.lattice]
    exact AddSubgroup.subset_closure ⟨j,rfl⟩

end Q484.Curve
