import U29ActualTraceBlocks
import Q484.MovingCompare.RoundNetwork
import Q484.Criterion.EntryFactors

namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Q484.Scales
open Q484.Local Q484.Division Q484.Compression Q484.MovingCompare NumberField
open scoped NumberField Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

private theorem u29_read_slot {κ : Type} [Fintype κ] [DecidableEq κ]
    (n rows N ℓ : ℕ) (M : (Fin (rows*ℓ) → Fin 2) → ℕ → Matrix κ κ ℂ)
    (left : Matrix (EndIndex (rows*ℓ) (Fintype.card (sliceData n rows N ℓ))) κ ℂ)
    (right : Matrix κ (EndIndex (rows*ℓ) (Fintype.card (sliceData n rows N ℓ))) ℂ)
    (j : Entry (rows*ℓ) (Fintype.card (sliceData n rows N ℓ))) :
    let read := fun a : SliceSlot n rows N ℓ =>
      (left * gaugeProduct (M (sliceWord n rows N ℓ a)) (rows*ℓ) * right)
        (sliceOutput n rows N ℓ a) (sliceInput n rows N ℓ a)
    roundChain M left right j =
      stationRead (H:=n) (m:=rows) (N:=N) (s:=ℓ) entryRead j.1 j.2 read := by
  intro read
  let z := sliceCoords n rows N ℓ j
  change roundChain M left right j = read ((z.1,z.2.1),z.2.2)
  simp only [roundChain, read, sliceWord, sliceInput, sliceOutput, z, sliceCoords,
    Equiv.coe_fn_mk, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

variable {F L : Type} [Field F] [NumberField F] [Fintype L]
    (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {n rows N ℓ : ℕ} (A digits ρ t : ℕ) (B cap : ℝ)
    (places : Finset (Ideal (𝓞 F)))
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    [∀ v i, DecidablePred (good v i)]
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n rows N ℓ ℂ)
    (lift : Ideal (𝓞 F) → L → F)
    (Zpre : StationStreams (rows*ℓ) (Fintype.card (sliceData n rows N ℓ)) t → ℝ)

def u29TraceWeight (z : ↥places × L × (F →ₐ[ℚ] ℂ)) : ℂ :=
  if good z.1.val z.2.1 z.2.2 then z.2.2 (lift z.1.val z.2.1) else 0

/-- Choose the two factors once per station and letter. No choice
depends on the input word, the power index or the value of an entry. -/
theorem u29_actual_trace_round_read (W : ℝ)
    (hcap : 1 ≤ cap) (hB : cap + 2 / (2:ℝ)^digits ≤ B) (hd : cap ≤ 2^digits)
    (hWB : W + 2 / (2:ℝ)^digits ≤ B) (hWd : W ≤ 2^digits)
    (hw : ∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter (good v i), ‖σ (lift v i)‖ ≤ W)
    (h : U29TraceBlocks H I A digits ρ t B cap places good Y lift Zpre) :
    let T := ↥places × L × (F →ₐ[ℚ] ℂ)
    let State := Fin A × (I × H)
    let d := Fintype.card (sliceData n rows N ℓ)
    let Endpt := EndIndex (rows*ℓ) d
    let weight := u29TraceWeight places good lift
    ∃ (blocks : T → ℕ → Fin 2 → Fin A → Matrix H H ℂ)
      (change : T → ℕ → Fin 2 → Matrix State State ℂ)
      (right : T → Matrix State Endpt ℂ)
      (left : T → Matrix Endpt State ℂ)
      (P : T → ℕ → Fin 2 → Matrix State (Fin ρ) ℂ)
      (Q : T → ℕ → Fin 2 → Matrix (Fin ρ) State ℂ),
      let M := fun z : T => fun w : Fin (rows*ℓ) → Fin 2 => fun i : ℕ =>
        let b := chainLetter w i
        assignedBlocks (repeatedInput I (blocks z i b)) + P z i b * Q z i b
      (∀ z i b, P z i b * Q z i b = change z i b) ∧
      (∀ z i b a j k, EntryRange digits B (blocks z i b a j k)) ∧
      (∀ z i b j k, EntryRange digits B (P z i b j k)) ∧
      (∀ z i b j k, EntryRange digits B (Q z i b j k)) ∧
      (∀ z i j, EntryRange digits B (right z i j)) ∧
      (∀ z i j, EntryRange digits B (left z i j)) ∧
      (∀ z, EntryRange digits B (weight z)) ∧
      (∀ z : T, good z.1.val z.2.1 z.2.2 → ‖weight z‖ ≤ W) ∧
      (∀ z : T, ¬good z.1.val z.2.1 z.2.2 → weight z = 0) ∧
      (∀ z : T, ∀ j : SliceSlot n rows N ℓ, good z.1.val z.2.1 z.2.2 →
        (left z * gaugeProduct (M z (sliceWord n rows N ℓ j)) (rows*ℓ) * right z)
          (sliceOutput n rows N ℓ j) (sliceInput n rows N ℓ j) =
            Y z.1.val z.2.1 z.2.2 j.1 j.2) ∧
      ∀ x : ChainEntries (rows*ℓ) d t,
        (∑ z : T, weight z * ∏ i, roundChain (M z) (left z) (right z) (x i)) =
          traceVector Zpre ((streamEntries (rows*ℓ) d t).symm x) := by
  intro T State d Endpt weight
  obtain ⟨blocks,change,right,left,hblocks,hrank,hchange,hright,hleft,readY,hv⟩ := h
  choose P Q hPQ hP hQ using fun z i b =>
    entryFactors (change z i b) (hrank z i b) (hchange z i b) hcap hB hd
  refine ⟨blocks,change,right,left,P,Q,?_⟩
  intro M
  let original := fun z : T => fun w : Fin (rows*ℓ) → Fin 2 => fun i : ℕ =>
    let b := chainLetter w i
    assignedBlocks (repeatedInput I (blocks z i b)) + change z i b
  have same : M = original := by
    funext z w i
    exact congrArg (fun C => assignedBlocks (repeatedInput I (blocks z i (chainLetter w i))) + C)
      (hPQ z i (chainLetter w i))
  refine ⟨hPQ,hblocks,hP,hQ,hright,hleft,?_,?_,?_,?_,?_⟩
  · intro z
    unfold weight u29TraceWeight
    split
    · rename_i hz
      exact entryRange_of_bound (hw z.1.val z.1.property z.2.1 z.2.2 (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hz⟩)) hWB hWd
    · exact entryRange_of_bound (by rw [norm_zero]; exact zero_le_one.trans hcap) hB hd
  · intro z hz
    unfold weight u29TraceWeight
    rw [if_pos hz]
    exact hw z.1.val z.1.property z.2.1 z.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
  · intro z hz
    unfold weight u29TraceWeight
    rw [if_neg hz]
  · rw [same]
    exact readY
  intro x
  rw [same]
  let read := fun z : T => fun a : SliceSlot n rows N ℓ =>
    (left z * gaugeProduct (original z (sliceWord n rows N ℓ a)) (rows*ℓ) * right z)
      (sliceOutput n rows N ℓ a) (sliceInput n rows N ℓ a)
  let coord := stationRead (H:=n) (m:=rows) (N:=N) (s:=ℓ) entryRead
  let y := (streamEntries (rows*ℓ) d t).symm x
  let π := (EuclideanSpace.proj y : EuclideanSpace ℂ (StationStreams (rows*ℓ) d t) →L[ℂ] ℂ)
  have entry (z : T) :
      (∏ i, roundChain (original z) (left z) (right z) (x i)) =
        π (sampleTensorFrob coord t (read z)) := by
    change _ = ∏ i, coord (x i).1 (x i).2 (read z)
    exact Finset.prod_congr rfl fun i _ =>
      u29_read_slot n rows N ℓ (original z) (left z) (right z) (x i)
  have projected := congrArg π hv
  simp only [map_sum, map_smul, smul_eq_mul, Finset.attach_eq_univ] at projected
  refine Eq.trans ?_ projected
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [entry]
  by_cases hg : good v.val i σ
  · simp only [weight, u29TraceWeight, hg, if_true] <;> rfl
  · simp only [weight, u29TraceWeight, hg, if_false, zero_mul]

#print axioms u29_actual_trace_round_read
end
end Q484.Unnumbered20
