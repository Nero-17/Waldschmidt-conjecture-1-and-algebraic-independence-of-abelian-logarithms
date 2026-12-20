import Q484.Curve.SectionTwelveBoundary
import Q484.Curve.SectionTwelveTwoAll
import Q484.Curve.SectionTwelveOne
import Q484.Curve.SectionTwelveTwo
import Q484.Curve.SectionTwelveOneHom

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module MvPolynomial
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski Lie.localAlgebra
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [Algebra k K] [IsAlgClosed K] {n : ℕ}

variable (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)

theorem sectionTwelveFillsGeneratedN7 (A Y : AbelianVariety k) (f : C ⟶ A.variety)
    (π : A.variety ⟶ Y.variety) [IsMonHom π] [LocallyOfFiniteType π.left] [Surjective π.left]
    (dim : topologicalKrullDim Y.variety.left ≤ 1)
    (gen : ∀ H : AddSubgroup A.points, IsClosed (H : Set A.points) →
      (∀ x y, stollCurvePoints C A f x - stollCurvePoints C A f y ∈ H) → H = ⊤) :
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
    have all : q.ker = ⊤ := gen q.ker cl (fun x y =>
      sub (AddSubgroup.subset_closure (Set.mem_range_self (x,y))))
    apply AddMonoidHom.mem_ker.mp
    rw [all]
    trivial
  obtain ⟨_,⟨x,rfl⟩⟩ := irr.nonempty
  exact proper (Set.eq_univ_of_forall fun b => ⟨x,(zero _).trans (zero b).symm⟩)

/-- §12.2 with one maximal tuple and subgroup, all places, and every
prescribed quotient, including both boundary dimensions. -/
theorem sectionTwelveBoundaryAllN7 (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety k) (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → K)) (hn : A.normalizedLog p chart L)
    (complement : ∀ (P X : AbelianVariety k) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Z : AbelianVariety k) (j : X.variety ⟶ Z.variety)
        (r : Z.variety ⟶ X.variety) (q : Z.variety ⟶ P.variety),
          IsMonHom r ∧ IsMonHom q ∧ j ≫ r = 𝟙 _ ∧ j ≫ q = i ∧ Etale q.left)
    (milne : ∀ B Y : AbelianVariety k, Module.Finite ℤ (sectionTwelveOneHom B Y))
    {c : ℕ → ℕ → ℝ} (ggk : GGKUniform stollVeryAmple c)
    (f : C ⟶ A.variety)
    (hxC : topologicalKrullDim C.left ≤ 1)
    (gen : ∀ (Z : Over (Spec (.of k))) [GrpObj Z] [IsCommMonObj Z]
      (i : Z ⟶ A.variety) [IsMonHom i] [IsClosedImmersion i.left],
      (∀ x y, ∃ z : fieldSource k ⟶ Z, z ≫ i =
        (stollCurvePoints C A f x - stollCurvePoints C A f y).toMul) → Surjective i.left)
    [Algebra k C.left.functionField]
    [∀ x : Pts, IsDiscreteValuationRing (stollStalk C x)]

    [∀ x : Pts, IsScalarTower k (stollStalk C x) C.left.functionField]
    (uniformizer : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (uniformizer x))

    (emptySection : ∃ D, stollSections C uniformizer irr D = ⊥)
    (existsSection : ∃ bound : ℤ, ∀ D, bound ≤ stollDegree D → stollSections C uniformizer irr D ≠ ⊥)
    :
    ∃ (r : ℕ) (g : Fin r → A.points) (F : FamilyGeometry A g),
      Set.range g ⊆ Γ ∧ LinearIndependent K (L ∘ g) ∧
      Submodule.span K (L '' Set.range g) = Submodule.span K (L '' (Γ : Set A.points)) ∧
      ∃ V : Submodule k (Fin n → k),
      (∀ v, v ∈ V ↔ ∀ y : Fin F.d → k, finrank k (columnsAt (stollMatrix chart F) y) = r →
        v ∈ columnsAt (stollMatrix chart F) y) ∧
      (∀ (q : ℕ) [Fact q.Prime] (T : Type) [NontriviallyNormedField T] [CharZero T]
        [CompleteSpace T] [IsAlgClosed T] [Algebra k T] [NormedAlgebra ℚ_[q] T],
        Dense {z : T | IsAlgebraic ℚ_[q] z} →
        ∀ N : A.points →+ (Fin n → T), A.normalizedLog q chart N →
        commonZeros Γ (stollCurvePoints C A f) L K = commonZeros Γ (stollCurvePoints C A f) N T ∧
        ∀ v : Fin n → k, v ∈ V ↔ algebraMap k T ∘ v ∈ Submodule.span T (N '' (Γ : Set A.points))) ∧
      ∃ (H : StollSubgroups A → AbelianVariety k)
        (inc : ∀ i, (H i).variety ⟶ A.variety) (mon : ∀ i, IsMonHom (inc i)),
      letI := mon
      (∀ i, IsClosedImmersion (inc i).left) ∧ (∀ i, subgroupPoints (H i) A (inc i) = i.val) ∧
      ∃ j : StollSubgroups A,
        subgroupLie (H j) A (inc j) chart ≤ V ∧
        (∀ i, subgroupLie (H i) A (inc i) chart ≤ V →
          subgroupPoints (H i) A (inc i) ≤ subgroupPoints (H j) A (inc j)) ∧
        (subgroupPoints (H j) A (inc j) : Set A.points) ⊆ logPreimage Γ L K ∧
        (n - finrank k (subgroupLie (H j) A (inc j) chart) = 0 →
          commonZeros Γ (stollCurvePoints C A f) L K = Set.univ) ∧
        (∀ (Y : AbelianVariety k) (π : A.variety ⟶ Y.variety) [IsMonHom π]
          [LocallyOfFiniteType π.left] [Surjective π.left],
          IsPullback (inc j).left (H j).variety.hom π.left Y.origin.left →
          topologicalKrullDim Y.variety.left = 1 →
          Function.Surjective (mapPoints A Y π ∘ stollCurvePoints C A f) ∧
          ∀ x m, 0 < (m : ℕ) → m • mapPoints A Y π (stollCurvePoints C A f x) = 0 →
            x ∈ commonZeros Γ (stollCurvePoints C A f) L K) ∧
        ∀ (Y : AbelianVariety k) (π : A.variety ⟶ Y.variety) [IsMonHom π] [LocallyOfFiniteType π.left] [Surjective π.left],
          IsPullback (inc j).left (H j).variety.hom π.left Y.origin.left →
          2 ≤ n - finrank k (subgroupLie (H j) A (inc j) chart) →
          ∀ (J : Type) [Fintype J] (v : Y.points → J → k), stollProjectiveEmbedding Y v →
    ∃ w : J → C.left.functionField, (∀ x a, v (mapPoints A Y π (stollCurvePoints C A f x)) a ≠ 0 →
      w a ≠ 0 ∧ ∀ b, ∃ u : stollStalk C x,
        algebraMap (stollStalk C x) C.left.functionField u = w b / w a ∧
        stollResidue C x u = v (mapPoints A Y π (stollCurvePoints C A f x)) b /
          v (mapPoints A Y π (stollCurvePoints C A f x)) a) ∧
    ∃ R : Pts →₀ ℤ, (∀ x, ∃ i, v (mapPoints A Y π (stollCurvePoints C A f x)) i ≠ 0 ∧
      ∃ h : w i ≠ 0, R x = stollPrincipal C hxC uniformizer irr (Units.mk0 (w i) h)⁻¹ x) ∧
    stollLinearDegree v (Set.range (mapPoints A Y π ∘ stollCurvePoints C A f)) ≤ (stollDegree R).toNat ∧
    (commonZeros Γ (stollCurvePoints C A f) L K).Finite ∧
    ((commonZeros Γ (stollCurvePoints C A f) L K).ncard : ℝ) ≤
      (stollDegree R).toNat *
      (max 1 (c (n - finrank k (subgroupLie (H j) A (inc j) chart))
        (stollLinearDegree v (Set.range (mapPoints A Y π ∘ stollCurvePoints C A f))))) ^
          (1 + finrank ℚ (TensorProduct ℤ ℚ (sectionTwelveOneHom F.B Y))) := by
  obtain ⟨r,g,F,hg,hi,hs,V,hV,places,H,inc,mon,closed,rep,j,inside,largest,sub,bound⟩ :=
    sectionTwelveTwo C main A chart good Γ p hd L hn complement milne ggk f hxC gen
      uniformizer irr emptySection existsSection
  letI := mon
  refine ⟨r,g,F,hg,hi,hs,V,hV,places,H,inc,mon,closed,rep,j,inside,largest,sub,?_,?_,bound⟩
  · intro hz
    have le : finrank k (subgroupLie (H j) A (inc j) chart) ≤ n := by
      simpa only [Module.finrank_pi, Fintype.card_fin] using
        (subgroupLie (H j) A (inc j) chart).finrank_le
    exact sectionTwelveBoundaryZero A (H j) (inc j) chart Γ L
      (fun v hv => ((places p K hd L hn).2 v).mp (inside hv)) (by omega) (stollCurvePoints C A f)
  · intro Y π mπ ft sur pb dim
    refine ⟨sectionTwelveFillsGeneratedN7 C A Y f π dim.le (stoll_scheme_generate C A f gen), ?_⟩
    refine commonZeros_torsion Γ (stollCurvePoints C A f) (mapPoints A Y π) L ?_
    intro a ha
    apply sub
    have hm : a ∈ (mapPoints A Y π).ker := ha
    rw [stoll_kernel_points (H j) A Y (inc j) π pb] at hm
    exact hm

#print axioms sectionTwelveBoundaryAllN7
end Q484.Curve
