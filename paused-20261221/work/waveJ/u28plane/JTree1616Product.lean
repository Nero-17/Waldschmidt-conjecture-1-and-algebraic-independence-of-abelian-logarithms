import JTree1616Degenerate
namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Perimeter Real
open scoped Classical

theorem completeContractProduct1616 {S J : Type} [Fintype S] [Fintype J] [DecidableEq J]
    (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (p : S → ℝ × ℝ) (D : J → S → Type) [∀ j i, Fintype (D j i)]
    (V : ∀ j, (∀ i, D j i) → ℂ) (E : S → Type) [∀ i, Fintype (E i)]
    (A : ∀ i, Matrix (E i) (∀ j, D j i) ℂ)
    (M : J → ℝ) (hm : ∀ j, 0 ≤ M j) (bound : ∀ j, f.cost S p (D j) (V j) ≤ M j) :
    f.cost S p E (contractSites A (siteProduct V)) ≤ ∑ j, M j := by
  have hsum : 0 ≤ ∑ j, M j := Finset.sum_nonneg (fun j _ => hm j)
  rcases subsingleton_or_nontrivial S with hS | hS
  · rw [completeCollapsed1616 f hf p E _]
    exact hsum
  by_cases hz : contractSites A (siteProduct V) = 0
  · obtain ⟨T,ht,a,y,hy⟩ := hf
    rw [hz,hy.value,ht.1.zero,mul_zero]
    exact hsum
  obtain ⟨Q,t,hn⟩ := (targetGeometry completeOrdinaryTargetsN6 (fun _ ht => ht.1)).normal f hf S p
  have hne (j : J) : V j ≠ 0 := by
    intro he
    apply hz
    funext x
    unfold contractSites
    apply Finset.sum_eq_zero
    intro y _
    apply mul_eq_zero.mpr
    right
    unfold siteProduct
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [he]; rfl)
  have hpos (j : J) : 0 < Q.value (D j) (V j) := zero_lt_one.trans_le
    (ordinary_one_le _ (hne j) (Q.value (D j)) (Q.value (fun _ => Unit)) (Q.mono _ (D j)) Q.unit)
  have hout : 0 < Q.value E (contractSites A (siteProduct V)) := zero_lt_one.trans_le
    (ordinary_one_le _ hz (Q.value E) (Q.value (fun _ => Unit)) (Q.mono _ E) Q.unit)
  have hmono := Q.mono E (fun i => ∀ j, D j i) A (siteProduct V)
  rw [Q.mult J D V] at hmono
  rw [hn.value E _ hz]
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (log_le_log hout hmono) (log_pos (by norm_num : (1 : ℝ) < 2)).le) hn.nonneg)
  rw [Real.log_prod (fun j _ => (hpos j).ne'), Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  simpa only [hn.value (D j) (V j) (hne j)] using bound j
end Q484.Unnumbered20
