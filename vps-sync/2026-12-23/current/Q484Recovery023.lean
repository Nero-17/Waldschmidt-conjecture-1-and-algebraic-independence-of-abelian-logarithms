import JPackSevenScanlonCall
open Q484.PackSeven CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem n7_recovery023_support {G : Type} [AddCommGroup G]
    (S : Set G) {n : ℕ} (D : Fin n → Set G)
    (hD : S = ⋃ l, D l) (w : Fin n → G → ℝ)
    (scanlon : ∀ l, ∃ B : ℝ, ∀ P : G,
      (∃ k : ℕ, 0 < k ∧ k • P = 0) → P ∉ D l → w l P ≤ B) :
    S = (⋃ l, D l) ∧
    ∃ B : Fin n → ℝ, ∀ P : G, (∃ k : ℕ, 0 < k ∧ k • P = 0) → P ∉ S →
      (∀ l, P ∉ D l ∧ w l P ≤ B l) ∧
      ∀ m : Fin n → ℕ, ∑ l, (m l : ℝ) * w l P ≤ ∑ l, (m l : ℝ) * B l := by
  choose B hB using scanlon
  refine ⟨hD,B,?_⟩
  intro P tors hi
  have avoid (l : Fin n) : P ∉ D l := by
    intro h
    apply hi
    rw [hD]
    exact Set.mem_iUnion.mpr ⟨l,h⟩
  refine ⟨fun l => ⟨avoid l,hB l P tors (avoid l)⟩,?_⟩
  intro m
  exact Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_left (hB l P tors (avoid l)) (Nat.cast_nonneg _)

theorem n7_recovery023_corpet
    (components : ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L],
    Dense {z : L | IsAlgebraic ℚ_[p] z} →
    ∀ (K : Type) [Field K] [Algebra K L] (M : IntermediateField ℚ_[p] L)
      [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
      (A : AbelianVariety K) (I : Type) [Fintype I]
      (f : A.variety.left ⟶ space I K) [IsClosedImmersion f],
      f ≫ projection I K = A.variety.hom →
      ∀ (i j : I), ∃ (n : ℕ) (m : Fin n → ℕ) (D : Fin n → Set (A.pointsOver L))
        (err : ℝ) (w : Fin n → A.pointsOver L → ℝ),
        {P : A.pointsOver L | ¬ inChart (P.toMul.left ≫ f) i} = (⋃ l, D l) ∧
        (∀ l, ∃ B : ℝ, ∀ P : A.pointsOver L,
          (∃ k : ℕ, 0 < k ∧ k • P = 0) → P ∉ D l → w l P ≤ B) ∧
        ∀ P : A.pointsOver L, ∀ hj : inChart (P.toMul.left ≫ f) j,
        (∀ k, ‖affineCoord (P.toMul.left ≫ f) j hj k‖ ≤ 1) →
        inChart (P.toMul.left ≫ f) i →
        Real.log (Finset.univ.sup' (show (Finset.univ : Finset I).Nonempty from
          ⟨j,Finset.mem_univ j⟩) (fun k => ‖affineCoord (P.toMul.left ≫ f) j hj k‖) /
          ‖affineCoord (P.toMul.left ≫ f) j hj i‖) ≤ err + ∑ l, (m l : ℝ) * w l P) :
    corpetReduction := by
  apply corpet_of_weil_components
  intro p hp L hL hzero halg hcomp hclosed dense K hK hKL M hfin hKM ht A I hI f hf hproj i j
  obtain ⟨n,m,D,err,w,hD,scan,hadd⟩ := components p L dense K M A I f hproj i j
  obtain ⟨hUnion,B,hB⟩ := n7_recovery023_support _ D hD w scan
  refine ⟨n,m,B,err,w,?_⟩
  intro P tors hj hint hi
  obtain ⟨_,hpos,he⟩ := n7_weil_maximal_chart (P.toMul.left ≫ f) i j hj hint hi
  exact ⟨hpos,he.symm.trans_le (hadd P hj hint hi),fun l => ((hB P tors (fun h => h hi)).1 l).2⟩

end Q484.Main

