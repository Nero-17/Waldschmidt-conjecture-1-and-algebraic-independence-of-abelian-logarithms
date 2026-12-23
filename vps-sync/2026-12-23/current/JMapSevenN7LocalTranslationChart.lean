import JMapSevenN7ActualTranslationLower
open Q484.Main CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Filter Topology
open Q484.Local Q484.AddGraph
open scoped CategoryTheory.MonObj Classical
namespace Q484.PackSeven
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem n7LocalTranslationChart (model : N7ReductionCorpetInput)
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
    (V : A.variety.left.Opens) (hV : IsAffineOpen V)
    (hit : ∀ᶠ x in 𝓝 (0 : E), (S x).toMul.left (⊥ : PrimeSpectrum L) ∈ V)
    (ha : ∀ a : Γ(A.variety.left, V), ∃ g : E → L, AnalyticAt L g 0 ∧
      ∀ᶠ x in 𝓝 (0 : E), ∀ hx : (S x).toMul.left (⊥ : PrimeSpectrum L) ∈ V,
        g x = ambientEval V (S x).toMul hx a) :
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
          inChart y i →
          (∀ x ∈ Metric.closedBall (0 : E) ρ,
            let z := (T + S x).toMul.left ≫ f
            ∃ hi : inChart z i, ∀ k, ‖affineCoord z i hi k‖ ≤ 1 / c') ∧
          ∀ s (hs : inChart y s),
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
  let H := fun x : E => (S x).toMul.left (⊥ : PrimeSpectrum L) ∈ V
  have h0 : H 0 := hit.self_of_nhds
  let D := fun x : E => if H x then S x else S 0
  have agree (x : E) (hx : H x) : D x = S x := if_pos hx
  have d0 : D 0 = S 0 := agree 0 h0
  have hd (x : E) : (D x).toMul.left (⊥ : PrimeSpectrum L) ∈ V := by
    by_cases hx : H x
    · rw [agree x hx]
      exact hx
    · rw [show D x = S 0 from if_neg hx]
      exact h0
  let ev := fun x : E => (ambientEval V (D x).toMul (hd x)).toRingHom
  have rep (x : E) : (D x).toMul.left = Spec.map (CommRingCat.ofHom (ev x)) ≫ hV.fromSpec :=
    (ambientEval_fromSpec V (D x).toMul (hd x) hV).symm
  have analytic (a : Γ(A.variety.left, V)) : AnalyticAt L (fun x => ev x a) 0 := by
    obtain ⟨g,hg,eq⟩ := ha a
    apply hg.congr
    filter_upwards [hit,eq] with x hx ex
    have move (u : A.pointsOver L) (hu : u.toMul.left (⊥ : PrimeSpectrum L) ∈ V)
        (e : u = S x) : ambientEval V (S x).toMul hx a = ambientEval V u.toMul hu a := by
      subst u
      rfl
    exact (ex hx).trans (move (D x) (hd x) (agree x hx))
  obtain ⟨c,hc,lower,pos,le,j,hz,P,origin,an,B,d,hB,hdpos,coeff,small,ball,cross⟩ :=
    n7ActualTranslationLower model p L dense K M π hirr A I f hf i D
      (d0.trans hS) hV.fromSpec ev rep analytic
  obtain ⟨δ,hδ,inV⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hit
  have same (x : E) (hx : x ∈ Metric.closedBall (0 : E) (min d δ)) : D x = S x :=
    agree x (inV (Metric.closedBall_subset_closedBall (min_le_right d δ) hx))
  have sub := Metric.closedBall_subset_closedBall (x := (0 : E)) (min_le_left d δ)
  refine ⟨c,hc,lower,pos,le,j,hz,P,?_⟩
  intro Y Q
  refine ⟨?_,?_,B,min d δ,hB,lt_min hdpos hδ,coeff,?_,?_,?_⟩
  · intro g k
    dsimp only [Y]
    rw [← d0]
    exact origin g k
  · intro k
    apply (an k).congr
    filter_upwards [hit] with x hx
    change n7ChartValue j k ((D x).toMul.left ≫ f) = n7ChartValue j k ((S x).toMul.left ≫ f)
    rw [agree x hx]
  · intro x hx k
    dsimp only [Y]
    rw [← same x hx, ← d0]
    exact small x (sub hx) k
  · intro x hx
    dsimp only [Y]
    rw [← same x hx]
    exact ball x (sub hx)
  intro T hT y hi
  constructor
  · intro x hx z₀
    let z := (T + D x).toMul.left ≫ f
    have ez : z₀ = z := by
      unfold z₀ z
      rw [same x hx]
    rw [ez]
    obtain ⟨s,hs,hX,_⟩ := lower y ⟨T,hT,rfl⟩ hi
    obtain ⟨Z,hZ⟩ := normalized_exists z
    obtain ⟨r,unit⟩ := hZ.unit
    have hr : inChart z r := (hZ.mem r).mp (by rw [unit]; exact one_ne_zero)
    have bound (k : I) : ‖affineCoord z r hr k‖ ≤ 1 := by
      have e := hZ.chart r hr k
      rw [unit,one_mul] at e
      rw [← e]
      exact hZ.bound k
    obtain ⟨_,_,_,sep,_,hzi⟩ := (cross T hT hi s hs hX).2 x (sub hx) r hr bound
    refine ⟨hzi,?_⟩
    intro k
    apply (le_div_iff₀ pos).mpr
    calc
      _ ≤ ‖affineCoord z i hzi k‖ * ‖affineCoord z r hr i‖ :=
        mul_le_mul_of_nonneg_left sep (norm_nonneg _)
      _ = ‖affineCoord z r hr k‖ := by
        rw [mul_comm, ← norm_mul, ← affineCoord_mul z r i hr hzi k]
      _ ≤ 1 := bound k
  · intro s hs X hX
    obtain ⟨sep,test⟩ := cross T hT hi s hs hX
    refine ⟨sep,?_⟩
    intro x hx
    dsimp only [Y]
    rw [← same x hx, ← d0]
    exact test x (sub hx)

#print axioms n7LocalTranslationChart
end Q484.PackSeven
