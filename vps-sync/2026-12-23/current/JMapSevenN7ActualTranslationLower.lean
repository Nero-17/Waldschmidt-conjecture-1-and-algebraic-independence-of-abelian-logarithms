import JMapSevenN7OriginChartChoice
import JMapSevenN7AnalyticTranslationChart
import JMapSevenN7ActualPointExpansion
import JMapSevenN7TorsionUniformCross
open Q484.Main CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Filter Topology
open Q484.Local Q484.AddGraph
open scoped CategoryTheory.MonObj Classical
namespace Q484.PackSeven
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private theorem n7ChooseTranslationPolys {K I : Type} [Field K] [Fintype I]
    (A : AbelianVariety K) (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom) (i j : I)
    (L : Type) [NontriviallyNormedField L] [Algebra K L] [IsAlgClosed L]
    (hz : (1 : Over.mk (fieldSpecMap K K) ⟶ A.variety).left
      (⊥ : PrimeSpectrum K) ∈ f ⁻¹ᵁ U K j) (g : I × I) :
    ∃ P : I → MvPolynomial (I ⊕ I ⊕ I) K,
      ∀ (T V : A.pointsOver L) (hs : inChart (T.toMul.left ≫ f) g.1)
        (hj : inChart (V.toMul.left ≫ f) j)
        (hr : inChart ((T+V).toMul.left ≫ f) g.2),
        let X := affineCoord (T.toMul.left ≫ f) g.1 hs
        let Y := affineCoord (V.toMul.left ≫ f) j hj
        let Z := affineCoord ((T+V).toMul.left ≫ f) g.2 hr
        X i * Z g.2 - X g.2 * Z i =
          ∑ k, MvPolynomial.eval (Sum.elim X (Sum.elim Y Z))
            (MvPolynomial.map (algebraMap K L) (P k)) *
            (Y k - algebraMap K L (ambientEval _
              (1 : Over.mk (fieldSpecMap K K) ⟶ A.variety) hz (ratios A f ![g.1,j,g.2] 1 k))) := by
  obtain ⟨D⟩ := standard_exists A f ![g.1,j,g.2]
  obtain ⟨_,P,_,evalP⟩ := n7ActualPointExpansion A f hf g.1 j g.2 L D hz
  refine ⟨P i g.2,?_⟩
  intro T V hs hj hr X Y Z
  let t : n7_graph_pairs A f g.1 j g.2 L := ⟨(T,V),hs,hj,hr⟩
  obtain ⟨_,_,_,_,expansion⟩ := evalP t
  exact expansion i g.2

theorem n7ActualTranslationLower (model : N7ReductionCorpetInput)
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
    [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
    (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) (I : Type) [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom) (i : I)
    {E : Type} [NormedAddCommGroup E] [NormedSpace L E]
    (S : E → A.pointsOver L) (hS : S 0 = 0)
    {R : Type} [CommRing R] (F : Spec (.of R) ⟶ A.variety.left)
    (ev : E → R →+* L)
    (rep : ∀ x, (S x).toMul.left = Spec.map (CommRingCat.ofHom (ev x)) ≫ F)
    (ha : ∀ a, AnalyticAt L (fun x => ev x a) 0) :
    ∃ c : ℝ, 0 < c ∧ (∀ y ∈ {y : Spec (.of L) ⟶ space I K |
      ∃ P : A.pointsOver L, (∃ k : ℕ, 0 < k ∧ k • P = 0) ∧ P.toMul.left ≫ f = y},
      inChart y i → ∃ j, ∃ hj : inChart y j,
      (∀ k, ‖affineCoord y j hj k‖ ≤ 1) ∧ 2 * c ≤ ‖affineCoord y j hj i‖ ∧
      ∀ b : L, ‖b - affineCoord y j hj i‖ ≤ c → c ≤ ‖b‖ ∧ b ≠ 0) ∧
    let c' := min c 1
    0 < c' ∧ c' ≤ 1 ∧
    ∃ j : I, ∃ hz : (1 : Over.mk (fieldSpecMap K K) ⟶ A.variety).left
        (⊥ : PrimeSpectrum K) ∈ f ⁻¹ᵁ U K j,
    ∃ P : I × I → I → MvPolynomial (I ⊕ I ⊕ I) K,
      let Y := fun k x => n7ChartValue j k ((S x).toMul.left ≫ f)
      let Q := fun g k => MvPolynomial.map (algebraMap K L) (P g k)
      (∀ (g : I × I) k, Y k 0 = algebraMap K L (ambientEval _
        (1 : Over.mk (fieldSpecMap K K) ⟶ A.variety) hz (ratios A f ![g.1,j,g.2] 1 k))) ∧
      (∀ k, AnalyticAt L (Y k) 0) ∧
      ∃ B ρ : ℝ, 0 < B ∧ 0 < ρ ∧
        (∀ g k, ∀ m : ↥(n7_common_support Q), ‖(Q g k).coeff m.val‖ ≤ B) ∧
        (∀ x ∈ Metric.closedBall (0 : E) ρ, ∀ k, ‖Y k x - Y k 0‖ < c' / B) ∧
        (∀ x ∈ Metric.closedBall (0 : E) ρ,
          ∃ hj : inChart ((S x).toMul.left ≫ f) j,
            (∀ k, Y k x = affineCoord ((S x).toMul.left ≫ f) j hj k) ∧
            Y j x = 1 ∧ (∀ k, ‖Y k x‖ ≤ 1) ∧
              Normalized ((S x).toMul.left ≫ f) (fun k => Y k x)) ∧
        ∀ T : A.pointsOver L, (∃ n : ℕ, 0 < n ∧ n • T = 0) →
          let y := T.toMul.left ≫ f
          inChart y i → ∀ s (hs : inChart y s),
          let X := affineCoord y s hs
          (∀ k, ‖X k‖ ≤ 1) → 2*c ≤ ‖X i‖ ∧
          ∀ x ∈ Metric.closedBall (0 : E) ρ,
            let z := (T + S x).toMul.left ≫ f
            ∀ r (hr : inChart z r),
            let Z := affineCoord z r hr
            (∀ k, ‖Z k‖ ≤ 1) → Z r = 1 ∧
            (X i * Z r - X r * Z i =
              ∑ k, MvPolynomial.eval (Sum.elim X (Sum.elim (fun a => Y a x) Z))
                (Q (s,r) k) * (Y k x - Y k 0)) ∧
            ‖X i * Z r - X r * Z i‖ < c' ∧ c' ≤ ‖Z i‖ ∧ Z i ≠ 0 ∧ inChart z i := by
  letI : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  obtain ⟨c,hc,lower,pos,lec,unif⟩ :=
    n7_torsion_uniform_cross model p L dense K M π hirr A I f hf i
  obtain ⟨j,hz,hmax,near⟩ := n7_origin_chart_choice (A:=A) f S hS F ev rep ha
  obtain ⟨origin,analytic,cont,δ,hδ,ball⟩ :=
    n7AnalyticTranslationChart A f i j i S hS hz hmax F ev rep ha near
  choose P hP using n7ChooseTranslationPolys A f hf i j L hz
  refine ⟨c,hc,lower,pos,lec,j,hz,P,?_⟩
  intro Y Q
  have originAll (g : I × I) (k : I) : Y k 0 = algebraMap K L (ambientEval _
      (1 : Over.mk (fieldSpecMap K K) ⟶ A.variety) hz (ratios A f ![g.1,j,g.2] 1 k)) :=
    origin k
  obtain ⟨B,d,hB,hd,coeff,small,cross⟩ :=
    unif Q (0 : E) (fun _ k => Y k) (fun _ k => cont k)
  refine ⟨originAll,analytic,B,min δ d,hB,lt_min hδ hd,coeff,?_,?_,?_⟩
  · exact fun x hx k => small x (Metric.closedBall_subset_closedBall (min_le_right δ d) hx) (i,i) k
  · exact fun x hx => ball x (Metric.closedBall_subset_closedBall (min_le_left δ d) hx)
  intro T hT y hi s hs X hX
  obtain ⟨sep,test⟩ := cross T hT hi s hs hX
  refine ⟨sep,?_⟩
  intro x hx z r hr Z hZ
  obtain ⟨hj,heq,_,bounded,_⟩ := ball x (Metric.closedBall_subset_closedBall (min_le_left δ d) hx)
  have ey : ∀ k, Y k x = affineCoord ((S x).toMul.left ≫ f) j hj k := heq
  have expansion : X i * Z r - X r * Z i =
      ∑ k, MvPolynomial.eval (Sum.elim X (Sum.elim (fun a => Y a x) Z))
        (Q (s,r) k) * (Y k x - Y k 0) := by
    simp_rw [ey, originAll (s,r)]
    exact hP (s,r) T (S x) hs hj hr
  have unit : Z r = 1 := affineCoord_self z r hr
  obtain ⟨strict,bound,ne⟩ := test x (Metric.closedBall_subset_closedBall (min_le_right δ d) hx)
    (s,r) (fun k => Y k x) Z r bounded hZ (by rw [unit,norm_one]) expansion
  exact ⟨unit,expansion,strict,bound,ne,(affineCoord_ne z r hr i).mp ne⟩

#print axioms n7ActualTranslationLower
end Q484.PackSeven
