import Q484.Curve.StollAllPlacesCount
import Q484.Curve.SigmaSplitActual
import Q484.Curve.SigmaComplementPolar
import Q484.Curve.SectionTwelveOneHom
import Q484.Curve.StollKernel

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module MvPolynomial
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski Lie.localAlgebra
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [Algebra k K] [IsAlgClosed K] {n : ℕ}

/-- Theorem 12.1. A single maximal tuple, possibly empty, works at every place.
The rank assertion is universal in the quotient with the specified scheme kernel. -/
theorem sectionTwelveOne (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety k) (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → K)) (hn : A.normalizedLog p chart L)
    (complement : ∀ (P X : AbelianVariety k) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Z : AbelianVariety k) (j : X.variety ⟶ Z.variety)
        (r : Z.variety ⟶ X.variety) (q : Z.variety ⟶ P.variety),
          IsMonHom r ∧ IsMonHom q ∧ j ≫ r = 𝟙 _ ∧ j ≫ q = i ∧ Etale q.left)
    (finite : ∀ B Y : AbelianVariety k, FiniteDimensional ℚ (stollHomSpace B Y)) :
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
        LinearIndependent T (N ∘ g) ∧
        Submodule.span T (N '' Set.range g) = Submodule.span T (N '' (Γ : Set A.points)) ∧
        logPreimage Γ L K = logPreimage Γ N T ∧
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
        ∀ (Y : AbelianVariety k) (π : A.variety ⟶ Y.variety) [IsMonHom π] [Surjective π.left],
          IsPullback (inc j).left (H j).variety.hom π.left Y.origin.left →
          FiniteDimensional ℚ (stollHomSpace F.B Y) ∧
          FiniteDimensional ℚ (Submodule.span ℚ (rationalTensor Y.points '' (mapPoints A Y π '' logPreimage Γ L K))) ∧
          finrank ℚ (Submodule.span ℚ (rationalTensor Y.points '' (mapPoints A Y π '' logPreimage Γ L K))) ≤
            finrank ℚ (stollHomSpace F.B Y) := by
  obtain ⟨r,g,hg,hi,hs,places⟩ := common_tuple_normalized main chart good Γ p hd L hn
  obtain ⟨F⟩ := family_geometry A g
  obtain ⟨x,hx,eq,spans⟩ := stoll_matrix_at main chart good F Γ p hd L hn hs
  let M := stollMatrix chart F
  have rank : finrank K (columnsAt M x) = r := by
    rw [spans,← hs,← Set.range_comp,finrank_span_eq_card hi,Fintype.card_fin]
  let V := ⨅ y : Fin F.d → k, ⨅ (_ : finrank k (columnsAt M y) = r), columnsAt M y
  have test (v : Fin n → k) : v ∈ V ↔ algebraMap k K ∘ v ∈ columnsAt M x := by
    simpa only [V,Submodule.mem_iInf,rank,Function.comp_def] using (algebraic_part_test M hx v).symm
  refine ⟨r,g,F,hg,hi,hs,V,?_,?_,?_⟩
  · intro v
    simp only [V,Submodule.mem_iInf,M]
  · intro q _ T _ _ _ _ _ _ ht N hN
    obtain ⟨ind,span,pre,alg⟩ := places q T ht N hN
    refine ⟨ind,span,pre,fun v => (test v).trans ?_⟩
    rw [spans]
    exact alg v
  obtain ⟨H,inc,mon,closed,rep,origin,add⟩ := stoll_scheme_all_subgroups K p A chart
  letI := mon
  letI := closed
  obtain ⟨j,inside,contained,maximum⟩ := maximal_lie_subgroup M hx Γ L spans
    (fun i => subgroupPoints (H i) A (inc i)) (fun i => subgroupLie (H i) A (inc i) chart)
    origin (fun i j => (add i j).imp fun _ h => h.1) (subgroup_faithful A chart good H inc add)
    (fun i => subgroup_tangent (H i) A (inc i) chart good p L hn)
  have largest (i : StollSubgroups A) (h : subgroupLie (H i) A (inc i) chart ≤ V) :=
    (maximum i (fun w hw => (algebraic_part_test M hx w).mp ((test w).mp (h hw)))).2
  refine ⟨H,inc,mon,closed,rep,j,fun v hv => (test v).mpr (inside v hv),largest,contained,?_⟩
  intro Y π mπ sur pb
  have kill : subgroupPoints (H j) A (inc j) ≤ (mapPoints A Y π).ker :=
    (stoll_kernel_points (H j) A Y (inc j) π pb).ge
  obtain ⟨m,P,hm,hP,dense⟩ := component_variety_dense F.P F.B F.f F.point F.image
  have split := sigma_split_actual K p sigmaMilneFiniteFlat (sigmaComplementPolar complement)
  letI := finite F.B Y
  refine ⟨inferInstance,stoll_hom_rank F.B Y P _ ?_⟩
  exact stoll_lift_actual main chart good F Γ p hd L hn x hx eq spans m P hm hP dense
    (fun R => split R F.B) H inc rep Y π
    (fun i h => (largest i (fun v hv => (test v).mpr (h v hv))).trans kill)

end Q484.Curve



