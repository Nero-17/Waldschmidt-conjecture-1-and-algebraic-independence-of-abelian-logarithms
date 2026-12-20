import Q484.Local.ClosedGroupDimension
import Q484.Curve.SectionTwelveBoundaryAllN7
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

/-- §12.2 with one maximal tuple and subgroup, all places, and every
prescribed quotient, including both boundary dimensions. -/
theorem sectionTwelveCodimensionN7 (main : allPlacesAbelianLogarithm)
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
          n - finrank k (subgroupLie (H j) A (inc j) chart) = 1 →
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
    letI := closed j
    have ke := section_twelve_two_kernel (H j) A Y (inc j) π pb
    have de := stoll_exact_lie_dimension K p A (H j) Y (inc j) π chart good ke
    have dy : finrank k (lieSpace Y.variety Y.origin) = 1 := by omega
    have low : topologicalKrullDim Y.variety.left ≤ 1 := by
      have le := Q484.Local.closedGroupDimension Y.variety Y.origin
      rw [dy] at le
      simpa using le
    refine ⟨sectionTwelveFillsGeneratedN7 C A Y f π low (stoll_scheme_generate C A f gen), ?_⟩
    refine commonZeros_torsion Γ (stollCurvePoints C A f) (mapPoints A Y π) L ?_
    intro a ha
    apply sub
    have hm : a ∈ (mapPoints A Y π).ker := ha
    rw [stoll_kernel_points (H j) A Y (inc j) π pb] at hm
    exact hm

#print axioms sectionTwelveCodimensionN7
end Q484.Curve
