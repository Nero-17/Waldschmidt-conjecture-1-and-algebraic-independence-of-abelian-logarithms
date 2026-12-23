import N50_Transport
import N50_Count
import N50_Plane

namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Real Finset
open scoped Classical
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false

private theorem n50_identity {S : Type} [Fintype S] (d : S → Type)
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] (V : (∀ i, d i) → ℂ) :
    contractSites (fun i => (1 : Matrix (d i) (d i) ℂ)) V = V := by
  funext x
  unfold contractSites
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    apply mul_eq_zero.mpr
    left
    exact Finset.prod_eq_zero (mem_univ i) (Matrix.one_apply_ne hi.symm)
  · simp

/- Identity at each site keeps every copy label. No check is contracted here. -/
private theorem n50_local_sum (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S U I : Type} [Fintype S] [Fintype U] [Fintype I] [DecidableEq I]
    (p : S → ℝ × ℝ) (e : S ↪ U) (x : U → ℝ × ℝ) (he : ∀ i, x (e i) = p i)
    {L M A : ℝ} (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M) (ha : 0 ≤ A)
    (D : S → Type) [∀ i, Fintype (D i)] (V : Fin 3 → (∀ i, D i) → ℂ)
    (single : ∀ j, geodesicLogBound p D (V j) (if j = 0 then M else A))
    (m : Fin 3 → Fin (Fintype.card I + 1)) :
    let W := sweepLocalWords I m
    geodesicCostBound p (fun i => I → D i)
      (∑ w ∈ W, sweepCellTensor D (fun _ => V) w)
      (((m 0).val : ℝ)*M + ((m 1).val + (m 2).val : ℝ)*A +
        L*(log (W.card : ℝ)/log 2)) := by
  intro W
  let f := fun j : Fin 3 => if j = 0 then M else A
  have hf (j) : 0 ≤ f j := by unfold f; split <;> assumption
  have hB : 0 ≤ ((m 0).val : ℝ)*M + ((m 1).val + (m 2).val : ℝ)*A := by positivity
  have cost (w : ↥W) : (∑ i, f (w.val i)) ≤
      ((m 0).val : ℝ)*M + ((m 1).val + (m 2).val : ℝ)*A := by
    apply le_of_eq
    have hw : ∀ j, (univ.filter fun i => w.val i = j).card = (m j).val :=
      (mem_filter.mp w.property).2
    calc
      _ = ∑ j : Fin 3, ∑ _i ∈ univ.filter (fun i => w.val i = j), f j := by
        have h : (∑ j : Fin 3, ∑ i ∈ univ.filter (fun i => w.val i = j), f (w.val i)) =
            ∑ i, f (w.val i) := sum_fiberwise_of_maps_to (fun i _ => mem_univ _) _
        rw [← h]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i hi =>
          congrArg f (mem_filter.mp hi).2
      _ = _ := by
        simp only [sum_const, hw, nsmul_eq_mul, Fin.sum_univ_three]
        norm_num [f] <;> ring
  have h := geodesicContractedSum1625 extension comparison p e x he tree hB
    (fun _ : I => D) (fun w : ↥W => fun i => V (w.val i))
    (fun i => I → D i) (fun _ i => (1 : Matrix (I → D i) (I → D i) ℂ))
    (fun w i => f (w.val i)) (fun _ _ => hf _) cost
    (fun w i => (geodesicLogBound_iff _ _ _ (hf (w.val i))).mp (single (w.val i)))
  have hs : (∑ w : ↥W, sweepCellTensor D (fun _ => V) w.val) =
      ∑ w ∈ W, sweepCellTensor D (fun _ => V) w :=
    W.sum_attach (sweepCellTensor D (fun _ => V))
  rw [← hs, ← Fintype.card_coe W]
  have hid :
      (∑ w : ↥W, contractSites (fun i => (1 : Matrix (I → D i) (I → D i) ℂ))
        (sweepCellTensor D (fun _ => V) w.val)) =
      ∑ w : ↥W, sweepCellTensor D (fun _ => V) w.val := by
    apply Finset.sum_congr rfl
    intro w _
    exact n50_identity (fun i => I → D i) (sweepCellTensor D (fun _ => V) w.val)
  rw [← hid]
  exact h

theorem n50_local (extension : atg33Placement25) (comparison : atg34Comparison25)
    {S J U : Type} [Fintype S] [Fintype J] [Fintype U]
    (support : J → Set S) (B : J → Type) [∀ j, Fintype (B j)]
    (hb : ∀ j, 0 < Fintype.card (B j))
    (D : S → Type) [∀ i, Fintype (D i)]
    (read : ∀ i, D i ≃ (∀ j, i ∈ support j → B j))
    (Z G E : (∀ i, D i) → ℝ) (split : originalIndicator support B D read = Z + G + E)
    (b q : ℕ) (hq : 0 < q) (p : S → ℝ × ℝ) (o : S)
    (e : S ↪ U) (x : U → ℝ × ℝ) (he : ∀ i, x (e i) = p i)
    {L M : ℝ} (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (hz : geodesicLogBound p D (fun y => (Z y : ℂ)) M)
    {r R : ℕ} {l u : ℝ} (hR : 0 < R) (t : GridProfile r R l u)
    (c : Fin r → Fin R) (shift : ℝ × ℝ) :
    let V := fun j : Fin 3 => fun y => ((if j = 1 then E y else if j = 2 then G y else Z y : ℝ) : ℂ)
    let m := t.val c
    let W := sweepLocalWords (Fin (R^3)) m
    let A := siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)
    let cost := ((m 0).val : ℝ)*M + ((m 1).val + (m 2).val : ℝ)*A +
      L*(log (W.card : ℝ)/log 2)
    let v := sweepFraction t.val c
    (W.card : ℝ) ≤ (2:ℝ)^((R:ℝ)^3 * patternEntropy v) ∧
    geodesicLogBound (fun i => shift + (R:ℝ)⁻¹ • p i) (fun i => Fin (R^3) → D i)
      (∑ w ∈ W, sweepCellTensor D (fun _ => V) w) (cost / R) := by
  intro V m W A cost v
  have tr := n50_transport support B hb D read Z G E split b q hq p o
  have ha : 0 ≤ A := (tr (V 1)).1
  have single (j : Fin 3) : geodesicLogBound p D (V j) (if j = 0 then M else A) := by
    split
    · subst j
      simpa [V] using hz
    · exact (tr (V j)).2
  refine ⟨(((n50_count r R l u hR).2 t).2.2 c).2.2, ?_⟩
  have h := n50_local_sum (I := Fin (R^3)) extension comparison p e x he tree hM ha D V single m
  have hlog : 0 ≤ log (W.card : ℝ) := by
    by_cases hw : W.card = 0
    · simp [hw]
    exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hw)
  have hL := tree.nonneg
  have hc : 0 ≤ cost := add_nonneg (by positivity)
    (mul_nonneg hL (div_nonneg hlog (log_nonneg (by norm_num))))
  have hr : 0 < (R:ℝ)⁻¹ := by positivity
  have scaled := geodesicLogBound.scaleActual extension comparison hc hr
    ((geodesicLogBound_iff _ _ _ hc).mpr h)
  rw [div_eq_inv_mul]
  intro T ht geo y hy
  apply scaled T ht geo y
  intro i j
  simpa only [cartesianLength, Prod.fst_add, Prod.snd_add, add_sub_add_left_eq_sub] using hy i j

#print axioms n50_local
end Q484.Spectral
