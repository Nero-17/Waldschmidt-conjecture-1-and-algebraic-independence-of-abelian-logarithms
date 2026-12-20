import Q484.Height.BernardiHeightMap
import Q484.Signed.CMPointFree
namespace Q484.Height
open Filter Topology Q484.Signed
variable {I G E K : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup K]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E]

theorem chosenPointSum {P : I → G} (free : LinearIndependent ℤ P) (i j : I) :
    P i ≠ 0 ∧ P i ≠ -P j ∧ P i + P j ≠ 0 := by
  have h : P i + P j ≠ 0 := by simpa using cm_point_sum_free free i j 1 (by decide)
  exact ⟨free.ne_zero i, fun e => h (by rw [e, neg_add_cancel]), h⟩

theorem chosenLogSum (loc : G →+ E) (q : G →+ K)
    (nz : ∀ᶠ A in comap loc (𝓝 0), A ≠ 0 → q A ≠ 0)
    {P : I → G} (free : LinearIndependent ℤ P) (i j : I) :
    q (P i) ≠ 0 ∧ q (P i + P j) = q (P i) + q (P j) ∧ q (P i) + q (P j) ≠ 0 := by
  obtain ⟨U,hu,H⟩ := bernardi_neighborhood loc nz
  letI : (U.comap loc).FiniteIndex := bernardi_comap_finiteIndex loc U hu
  obtain ⟨n,hn,mem⟩ := common_local_multiple (A := fun _ : Unit => G) (fun _ => U.comap loc)
  have nonzero (A : G) (ha : n • A ≠ 0) : q A ≠ 0 := by
    intro he
    apply H (n • A) (mem () A) ha
    rw [map_nsmul, he, smul_zero]
  refine ⟨nonzero _ (cm_point_free free i n hn), map_add q _ _, ?_⟩
  rw [← map_add]
  exact nonzero _ (cm_point_sum_free free i j n hn)

#print axioms chosenPointSum
#print axioms chosenLogSum
end Q484.Height
