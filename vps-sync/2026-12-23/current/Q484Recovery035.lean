import Q484Recovery014
import JPackSevenDoubleCompare
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem n7_recovery035_uniform
    {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    (π : n7_integer_ring M) (hirr : Irreducible π)
    {I K : Type} [Field K] [Fintype I]
    (S : I → Set (I → valuationSubring p L)) (i : I) :
    let ρ := ‖(n7_integer_map M π : L)‖
    0 < ρ ∧ ρ < 1 ∧
    ∃ N : ℕ, ∀ (y : Spec (.of L) ⟶ space I K) (j r : I)
      (hj : inChart y j) (hr : inChart y r) (a b : I → valuationSubring p L)
      (ha : a ∈ S j) (hb : b ∈ S r),
      (∀ t, (a t : L) = affineCoord y j hj t) →
      (∀ t, (b t : L) = affineCoord y r hr t) →
      ρ ^ N * n7_dm_dist M π (S j) i a ha ≤ n7_dm_dist M π (S r) i b hb ∧
      ρ ^ N * n7_dm_dist M π (S r) i b hb ≤ n7_dm_dist M π (S j) i a ha ∧
      (n7_dm_dist M π (S j) i a ha = 0 ↔ ¬ inChart y i) ∧
      (n7_dm_dist M π (S r) i b hb = 0 ↔ ¬ inChart y i) := by
  classical
  intro ρ
  obtain ⟨hne,hlt⟩ := n7_integer_small M π hirr
  have hp : 0 < ρ := norm_pos_iff.mpr hne
  have one (j : I) : ∃ n : ℕ, ∀ (y : Spec (.of L) ⟶ space I K)
      (hj : inChart y j) (a : I → valuationSubring p L) (ha : a ∈ S j),
      (∀ t, (a t : L) = affineCoord y j hj t) →
      ‖(a i : L)‖ ≤ n7_dm_dist M π (S j) i a ha ∧
      ρ ^ n * n7_dm_dist M π (S j) i a ha ≤ ‖(a i : L)‖ ∧
      (n7_dm_dist M π (S j) i a ha = 0 ↔ ¬ inChart y i) :=
    n7_recovery014_chart (K := K) M π hirr (S j) i j
  choose n hn using one
  have pow (j : I) : ρ ^ Finset.univ.sup n ≤ ρ ^ n j :=
    pow_le_pow_of_le_one hp.le hlt.le (Finset.le_sup (f := n) (Finset.mem_univ j))
  refine ⟨hp,hlt,Finset.univ.sup n,?_⟩
  intro y j r hj hr a b ha hb hca hcb
  obtain ⟨la,ua,za⟩ := hn j y hj a ha hca
  obtain ⟨lb,ub,zb⟩ := hn r y hr b hb hcb
  obtain ⟨_,_,_,_,hu⟩ := n7_chart_unit y j r hj hr a b hca hcb
  have eq := (hu i).2.2
  exact ⟨(mul_le_mul_of_nonneg_right (pow j) ((norm_nonneg _).trans la)).trans
      (ua.trans (eq.le.trans lb)),
    (mul_le_mul_of_nonneg_right (pow r) ((norm_nonneg _).trans lb)).trans
      (ub.trans (eq.ge.trans la)),za,zb⟩
end Q484.PackSeven
