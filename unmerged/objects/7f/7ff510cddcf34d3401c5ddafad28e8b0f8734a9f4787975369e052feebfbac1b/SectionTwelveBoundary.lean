import Q484.Curve.StollSchemeKernel
import Q484.Curve.StollLieDimension

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K]

/-- §12.2. Full tangent dimension forces every algebraic point into the zero set. -/
theorem sectionTwelveBoundaryZero {n : ℕ} (A H : AbelianVariety k)
    (i : H.variety ⟶ A.variety) [IsMonHom i] (chart : A.parameters (Fin n))
    (Γ : AddSubgroup A.points) (L : A.points →+ (Fin n → K))
    (inside : ∀ v ∈ subgroupLie H A i chart,
      algebraMap k K ∘ v ∈ Submodule.span K (L '' (Γ : Set A.points)))
    (dim : finrank k (subgroupLie H A i chart) = n)
    {X : Type} (f : X → A.points) : commonZeros Γ f L K = Set.univ := by
  let W := Submodule.span K (L '' (Γ : Set A.points))
  have le : n ≤ finrank K W := dim.ge.trans (stoll_tangent_rank (subgroupLie H A i chart) W inside)
  have full : W = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    simpa only [finrank_top, Module.finrank_pi, Fintype.card_fin] using le
  rw [commonZeros_eq]
  apply Set.eq_univ_of_forall
  intro x
  change L (f x) ∈ W
  rw [full]
  trivial

variable (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)

/-- §12.2. The projected curve fills every quotient of dimension at most one. -/
theorem sectionTwelveBoundaryFills (A Y : AbelianVariety k) (f : C ⟶ A.variety)
    (π : A.variety ⟶ Y.variety) [IsMonHom π] [LocallyOfFiniteType π.left] [Surjective π.left]
    (dim : topologicalKrullDim Y.variety.left ≤ 1)
    (gen : Dense (AddSubgroup.closure (Set.range fun z : Pts × Pts =>
      stollCurvePoints C A f z.1 - stollCurvePoints C A f z.2) : Set A.points)) :
    Function.Surjective (mapPoints A Y π ∘ stollCurvePoints C A f) := by
  letI := stoll_points_t1 Y
  letI := stoll_points_irreducible C
  letI := stoll_variety_irreducible Y
  letI := Y.noetherian_space
  obtain ⟨hf,hq,surj,_⟩ := stoll_scheme_maps C A Y f π
  let q := mapPoints A Y π
  let e := stollCurvePoints C A f
  have closed : IsClosed (Set.range (q ∘ e)) := by
    have eq : q ∘ e = stollCurvePoints C Y (f ≫ π) := by
      funext x
      apply Additive.toMul.injective
      exact Category.assoc x f π
    rw [eq]
    exact stoll_points_closed C Y _
  have irr : IsIrreducible (Set.range (q ∘ e)) := by
    simpa only [Set.image_univ] using
      ((IrreducibleSpace.isIrreducible_univ Pts).image (q ∘ e) (hq.comp hf).continuousOn)
  apply Set.range_eq_univ.mp
  by_contra proper
  have fin := stoll_closed_curve (fun x : Y.points => pointSupport Y.variety x.toMul) ⟨rfl⟩
    (fun _ _ h => Additive.toMul.injective (stoll_support_injective Y.variety h))
    (stoll_support_range Y.variety) dim _ closed proper
  refine stoll_image_infinite (q ∘ e) irr ?_ fin
  intro y
  by_contra! h
  have sub : AddSubgroup.closure (Set.range fun z : Pts × Pts => e z.1 - e z.2) ≤ q.ker := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨z,rfl⟩
    change q (e z.1 - e z.2) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr ((h z.1).symm.trans (h z.2))
  have cl : IsClosed (q.ker : Set A.points) :=
    (show IsClosed ({0} : Set Y.points) from isClosed_singleton).preimage hq
  have zero (b : Y.points) : b = 0 := by
    obtain ⟨a,rfl⟩ := surj b
    exact AddMonoidHom.mem_ker.mp (closure_minimal
      (show (AddSubgroup.closure (Set.range fun z : Pts × Pts => e z.1 - e z.2) :
        Set A.points) ⊆ (q.ker : Set A.points) from sub) cl (gen a))
  obtain ⟨_,⟨x,rfl⟩⟩ := irr.nonempty
  exact proper (Set.eq_univ_of_forall fun b => ⟨x,(zero _).trans (zero b).symm⟩)

/-- §12.2. The final implication isolates infinitude of elliptic torsion
(Milne, Abelian Varieties, Remark 8.4). -/
theorem sectionTwelveBoundaryOne (A H Y : AbelianVariety k) (f : C ⟶ A.variety)
    (i : H.variety ⟶ A.variety) [IsMonHom i]
    (π : A.variety ⟶ Y.variety) [IsMonHom π] [LocallyOfFiniteType π.left] [Surjective π.left]
    (pb : IsPullback i.left H.variety.hom π.left Y.origin.left)
    (dim : topologicalKrullDim Y.variety.left = 1)
    (gen : Dense (AddSubgroup.closure (Set.range fun z : Pts × Pts =>
      stollCurvePoints C A f z.1 - stollCurvePoints C A f z.2) : Set A.points))
    {n : ℕ} (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (Γ : AddSubgroup A.points) (L : A.points →+ (Fin n → K)) (hn : A.normalizedLog p chart L)
    (inside : ∀ v ∈ subgroupLie H A i chart,
      algebraMap k K ∘ v ∈ Submodule.span K (L '' (Γ : Set A.points))) :
    let q := mapPoints A Y π
    let e := stollCurvePoints C A f
    Function.Surjective (q ∘ e) ∧
    (∀ x m, 0 < (m : ℕ) → m • q (e x) = 0 → x ∈ commonZeros Γ e L K) ∧
    ({y : Y.points | ∃ m : ℕ, 0 < m ∧ m • y = 0}.Infinite → (commonZeros Γ e L K).Infinite) := by
  intro q e
  have fills := sectionTwelveBoundaryFills C A Y f π dim.le gen
  have kernel (a : A.points) (ha : q a = 0) : a ∈ logPreimage Γ L K := by
    have hm : a ∈ (mapPoints A Y π).ker := ha
    rw [stoll_kernel_points H A Y i π pb] at hm
    have inc : Submodule.span K ((fun v : Fin n → k => algebraMap k K ∘ v) ''
        (subgroupLie H A i chart : Set (Fin n → k))) ≤
        Submodule.span K (L '' (Γ : Set A.points)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v,hv,rfl⟩
      exact inside v hv
    exact inc (subgroup_tangent H A i chart good p L hn a hm)
  exact ⟨fills,commonZeros_torsion Γ e q L kernel,commonZeros_infinite Γ e q L kernel fills⟩

/-- Milne, Abelian Varieties (1986), Remark 8.4, pp. 115–116, in dimension one.
The size of each positive multiplication kernel already implies infinitude. -/
theorem sectionTwelveBoundaryTorsion (Y : AbelianVariety k)
    (card : ∀ m : ℕ, 0 < m → {y : Y.points | m • y = 0}.ncard = m ^ 2) :
    {y : Y.points | ∃ m : ℕ, 0 < m ∧ m • y = 0}.Infinite := by
  intro fin
  let T : Set Y.points := {y | ∃ m : ℕ, 0 < m ∧ m • y = 0}
  have sub : {y : Y.points | (T.ncard + 1) • y = 0} ⊆ T :=
    fun _ hy => ⟨T.ncard + 1, Nat.succ_pos _, hy⟩
  have bound := Set.ncard_le_ncard sub fin
  rw [card _ (Nat.succ_pos _)] at bound
  change (T.ncard + 1) ^ 2 ≤ T.ncard at bound
  nlinarith

end Q484.Curve



