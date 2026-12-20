import Q484.JointCrystal.ManyPairSymbolicBounds
namespace Q484.JointCrystal
open Q484.HeightGrid Q484.Smooth Q484.Mixed Q484.PositiveSection Q484.Readout MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {F L T P V U Y : Type} [Field F] [CharZero F] [Field L] [Algebra L F]
    [Fintype T] [Fintype P] [Fintype Y] {n : ℕ}

theorem manyPairSymbolicRows (denom : T → P)
    (Z : Fin n → Fin n → MvPolynomial V F) (W : Fin n → T × P → MvPolynomial (T × P) F)
    (q : U → MvPolynomial (T × P) L) (point : Y → T → P → F)
    (σ : F →ₐ[ℚ] ℂ) (J d e D : ℕ) (H G B X : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d) (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hD : ∀ i j, (Z i j).totalDegree ≤ D)
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hq : ∀ u, nodeMass σ 1 (MvPolynomial.map (algebraMap L F) (q u)) ≤ H)
    (hw : ∀ i j, nodeMass σ 1 (W i j) ≤ G)
    (hZ : ∀ i j, nodeMass σ 1 (Z i j) ≤ B)
    (hx : ∀ y, (∀ t, point y t (denom t) ≠ 0) → ∀ j : T × P,
      ‖σ (point y j.1 j.2 / point y j.1 (denom j.1))‖ ≤ X)
    (u : Y → U) (k : Y → Fin n → ℕ) (hk : ∀ y, (∑ i, k y i) ≤ J) :
    let a := fun y => manyPairSymbolicJet denom (manyPairField Z W) q (point y) (u y) (k y)
    (∀ y, (a y).totalDegree ≤ J*D) ∧
    ∑ y, nodeMass σ 1 (a y) ≤ (Fintype.card Y:ℝ) *
      ((1+(n:ℝ)*(n*B))^J * ((1+Fintype.card (T × P) * G * ((d+J*e:ℕ):ℝ))^J * H * (max X 1)^(d+J*e))) := by
  intro a
  let x := fun y (j : T × P) => point y j.1 j.2 / point y j.1 (denom j.1)
  let f := fun y => MvPolynomial.map (algebraMap L F) (q (u y))
  have ha (y : Y) (hy : ∀ t, point y t (denom t) ≠ 0) :
      a y = manyPairFieldJet Z W (f y) (x y) (k y) := by
    simp only [a,manyPairSymbolicJet,if_pos hy,manyPairFieldJet,f,map_map,x,Function.comp_def]
  constructor
  · intro y
    by_cases hy : ∀ t, point y t (denom t) ≠ 0
    · rw [ha y hy]
      exact (manyPairFieldJet_degree Z W _ _ _ hD).trans (Nat.mul_le_mul_right D (hk y))
    · simp [a,manyPairSymbolicJet,hy]
  · rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : ∀ t, point y t (denom t) ≠ 0
    · rw [ha y hy]
      exact manyPairFieldPrice Z (x y) σ W (f y) J d e H G
        (by
          unfold f totalDegree
          apply Finset.sup_le
          intro b hb
          have hm : b ∈ (q (u y)).support := by
            simp only [mem_support_iff,coeff_map] at hb ⊢
            exact fun h => hb (by rw [h,map_zero])
          exact (le_totalDegree hm).trans (hd _)) he hG (hq _) hw hB hZ (hx y hy) _ (hk y)
    · simp only [a,manyPairSymbolicJet,if_neg hy,gridNodeSimplex,map_zero,simplexMass,
        support_zero,Finset.sum_empty]
      positivity

#print axioms manyPairSymbolicRows
end
end Q484.JointCrystal
