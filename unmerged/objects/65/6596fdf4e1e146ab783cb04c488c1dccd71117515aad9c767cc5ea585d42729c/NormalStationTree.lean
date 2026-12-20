import Q484.Spectral.StationDiameter
import Q484.Perimeter.Tree

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Perimeter Real
open scoped Classical
set_option maxHeartbeats 2200000

theorem normal_station_tree {s : ℕ} {U : ℝ} (hs : 0 < s) (hu : 40 ≤ U) (hsU : (s : ℝ) ≤ U) :
    ∃ L, TreeSpan (chainPosition s U) Set.univ L ∧ L ≤ 3 := by
  have hp : 0 < U := by linarith
  have h1 : 1 ≤ U := by linarith
  let p := chainPosition s U
  let root : ChainSites s := .inr ⟨0,hs⟩
  obtain ⟨_,_,hx,_,_⟩ := stationAbscissa_bounds hs (show 8 ≤ U by linarith) hsU
  have near (i : Fin s) :
      1/2 - (U^3)⁻¹ ≤ (p (.inr i)).1 ∧ (p (.inr i)).1 ≤ 1/2 ∧
      0 ≤ (p (.inr i)).2 ∧ (p (.inr i)).2 ≤ (U^3)⁻¹ := by
    obtain ⟨h0,hl,hr⟩ := hx i.val i.isLt
    refine ⟨hl,hr,?_,?_⟩
    · simp only [p,chainPosition,stationPoint]
      positivity
    · simp only [p,chainPosition,stationPoint]
      have hi : (U^20)⁻¹ ≤ (U^3)⁻¹ := by
        rw [← one_div, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by decide : 3 ≤ 20))
      nlinarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (U^20)⁻¹), hi]
  have dist (i : Fin s) : cartesianLength (p root) (p (.inr i)) ≤ U⁻¹ := by
    obtain ⟨ha,hb,hc,hd⟩ := near ⟨0,hs⟩
    obtain ⟨he,hf,hg,hh⟩ := near i
    have small : 2*(U^3)⁻¹ ≤ U⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div U, div_le_div_iff₀ (by positivity) hp, one_mul]
      nlinarith only [mul_le_mul_of_nonneg_right (show 2 ≤ U^2 by nlinarith) hp.le]
    unfold cartesianLength root
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hX : ((p (.inr ⟨0,hs⟩)).1 - (p (.inr i)).1)^2 ≤ ((U^3)⁻¹)^2 :=
      sq_le_sq' (by linarith) (by linarith)
    have hY : ((p (.inr ⟨0,hs⟩)).2 - (p (.inr i)).2)^2 ≤ ((U^3)⁻¹)^2 :=
      sq_le_sq' (by linarith) (by linarith)
    nlinarith only [hX,hY,pow_le_pow_left₀ (by positivity) small 2,sq_nonneg ((U^3)⁻¹)]
  let base : Set (ChainSites s) := {.inl 1,.inl 0,root}
  have beginTree : ∃ L, TreeSpan p base L ∧ L ≤ 2 := by
    have start : TreeSpan p {root} 0 := .root root
    have second := TreeSpan.step (a := root) (b := Sum.inl 0) start (by simp) (by simp [root])
    have third := TreeSpan.step (a := root) (b := Sum.inl 1) second (by simp) (by simp [root])
    refine ⟨_,third,?_⟩
    unfold p
    linarith only [chainPosition_length_le hs hu hsU root (.inl 0),
      chainPosition_length_le hs hu hsU root (.inl 1)]
  have span (T : Finset (Fin s)) :
      ∃ L, TreeSpan p (base ∪ Sum.inr '' (T : Set (Fin s))) L ∧ L ≤ 2 + T.card * U⁻¹ := by
    induction T using Finset.induction_on with
    | empty => simpa using beginTree
    | @insert i T hi ih =>
      obtain ⟨L,prev,bound⟩ := ih
      have hset : base ∪ Sum.inr '' (↑(insert i T) : Set (Fin s)) =
          insert (Sum.inr i) (base ∪ Sum.inr '' (T : Set (Fin s))) := by
        ext x
        simp only [Set.mem_union, Set.mem_image, Finset.mem_coe, Finset.mem_insert, Set.mem_insert_iff]
        aesop
      rw [hset,Finset.card_insert_of_notMem hi,
        Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
      by_cases h : Sum.inr i ∈ base ∪ Sum.inr '' (T : Set (Fin s))
      · rw [Set.insert_eq_of_mem h]
        exact ⟨L,prev,bound.trans (le_add_of_nonneg_right (by positivity))⟩
      · exact ⟨_,TreeSpan.step (a := root) prev (by simp [base]) h,add_le_add bound (dist i)⟩
  obtain ⟨L,tree,bound⟩ := span Finset.univ
  have whole : base ∪ Sum.inr '' (↑(Finset.univ : Finset (Fin s)) : Set (Fin s)) = Set.univ := by
    ext i
    cases i with
    | inl j => fin_cases j <;> simp [base]
    | inr j => simp
  rw [whole] at tree
  refine ⟨L,tree,bound.trans ?_⟩
  rw [Finset.card_univ,Fintype.card_fin,← div_eq_mul_inv]
  linarith [(div_le_one hp).mpr hsU]

#print axioms normal_station_tree
end Q484.Unnumbered20


