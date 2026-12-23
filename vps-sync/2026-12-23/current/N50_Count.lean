import N50_Regroup
import Q484.Spectral.SweepGrid

namespace Q484.Spectral
open Finset Real
open scoped Classical

/- Lines 5195–5203. First choose the support. Within that support the
subset carrying letter 1 determines all letters, including at k=0,n. -/
theorem n50_positions {I : Type} [Fintype I] (W : Finset (I → Fin 3))
    (k : ℕ) (hw : ∀ w ∈ W, correctionCount w = k) :
    W.card ≤ (Fintype.card I).choose k * 2^k := by
  let pos := fun w : I → Fin 3 => univ.filter fun i => w i ≠ 0
  let ones := fun w : I → Fin 3 => univ.filter fun i => w i = 1
  have hp : (W : Set (I → Fin 3)).MapsTo pos (univ.powersetCard k : Finset (Finset I)) := by
    intro w h
    exact mem_powersetCard.mpr ⟨subset_univ _, hw w h⟩
  rw [card_eq_sum_card_fiberwise hp]
  calc
    _ ≤ ∑ _s ∈ (univ : Finset I).powersetCard k, 2^k := by
      refine sum_le_sum fun s hs => ?_
      have hc := (mem_powersetCard.mp hs).2
      have sub (w : I → Fin 3) (h : pos w = s) : ones w ⊆ s := by
        rw [← h]
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _, by rw [(mem_filter.mp hi).2]; decide⟩
      have inj : Set.InjOn ones ↑(W.filter fun w => pos w = s) := by
        intro w hw' z hz' h
        have eq := (mem_filter.mp hw').2.trans (mem_filter.mp hz').2.symm
        funext i
        have a : w i ≠ 0 ↔ z i ≠ 0 := by
          simpa only [pos, mem_filter, mem_univ, true_and] using
            (show i ∈ pos w ↔ i ∈ pos z by rw [eq])
        have b : w i = 1 ↔ z i = 1 := by
          simpa only [ones, mem_filter, mem_univ, true_and] using
            (show i ∈ ones w ↔ i ∈ ones z by rw [h])
        omega
      calc
        _ = ((W.filter fun w => pos w = s).image ones).card :=
          (card_image_of_injOn inj).symm
        _ ≤ s.powerset.card := card_le_card (by
          intro t ht
          obtain ⟨w,hw',rfl⟩ := mem_image.mp ht
          exact mem_powerset.mpr (sub w (mem_filter.mp hw').2))
        _ = 2^k := by rw [card_powerset,hc]
    _ = _ := by rw [sum_const, smul_eq_mul, card_powersetCard, card_univ]

/- Use exactly the GridProfile and local words of n50_regroup. -/
theorem n50_count (r R : ℕ) (l u : ℝ) (hR : 0 < R) :
    Fintype.card (GridProfile r R l u) ≤ (R^3+1)^(3*R^r) ∧
    ∀ p : GridProfile r R l u,
      gridCorrection r R l u p ∈ Set.Icc (0:ℝ) 1 ∧
      gridCorrection r R l u p ≤ l+u ∧
      ∀ c : Fin r → Fin R,
        let W := sweepLocalWords (Fin (R^3)) (p.val c)
        let k := (p.val c 1).val + (p.val c 2).val
        let v := sweepFraction p.val c
        W.card ≤ (R^3).choose k * 2^k ∧
        v ∈ Set.Icc (0:ℝ) 1 ∧
        (W.card : ℝ) ≤ (2:ℝ)^((R:ℝ)^3 * patternEntropy v) := by
  constructor
  · unfold GridProfile
    rw [Fintype.card_coe]
    exact sweepProfileCount _ R r (by simp) (by simp)
  intro p
  obtain ⟨hv,ha⟩ := gridValid r R l u hR p
  refine ⟨hv,ha,?_⟩
  letI : NeZero R := ⟨hR.ne'⟩
  obtain ⟨p,hp⟩ := p
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
  intro c W k v
  have hfix : ∀ z ∈ W, correctionCount z = correctionCount (w c) := by
    intro z hz
    have h := (mem_filter.mp hz).2
    rw [sweepProfileCorrections w c, ← h 1, ← h 2]
    exact sweepProfileCorrections (fun _ : Fin r → Fin R => z) c
  have hk : correctionCount (w c) = k := sweepProfileCorrections w c
  obtain ⟨hs,hf⟩ := sweepFraction_spec w c
  refine ⟨?_,hs,?_⟩
  · simpa only [Fintype.card_fin] using
      n50_positions W k (fun z hz => (hfix z hz).trans hk)
  · have h := sweepPatterns W (correctionCount (w c)) (card_le_univ _) hfix v hs.1 hs.2 hf
    simpa only [Fintype.card_fin, Nat.cast_pow, patternEntropy] using h

#print axioms n50_positions
#print axioms n50_count
end Q484.Spectral
