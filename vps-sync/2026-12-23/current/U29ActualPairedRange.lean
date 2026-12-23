import U29PairedTraceFactors
import U29CommonRoundingTail
import U29ActualTraceBlocks
namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Q484.Scales
open Q484.Local Q484.Division Q484.Compression Q484.MovingCompare NumberField
open scoped NumberField Classical
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {F L : Type} [Field F] [NumberField F] [Fintype L]
    (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {n rows N ℓ : ℕ} (A digits ρ t : ℕ) (B cap : ℝ)
    (places : Finset (Ideal (𝓞 F)))
    (reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n rows N ℓ ℂ)
    (lift : Ideal (𝓞 F) → L → F)
    (Zpre : StationStreams (rows*ℓ) (Fintype.card (sliceData n rows N ℓ)) t → ℝ)

/-- The old digit count controls the accuracy only. Derive the new
magnitude certificate before factoring the same corrections. -/
theorem u29_actual_paired_range (k : ℕ) (W : ℝ) (hB : B = (2:ℝ)^k)
    (hdis : ∀ v ∈ places, ∀ i, Disjoint (reps v i) ((reps v i).image conjEmbedding))
    (hconj : ∀ v i σ a b, Y v i (conjEmbedding σ) a b = star (Y v i σ a b))
    (hcap : 1 ≤ cap) (hc : cap ≤ B) (hwB : W ≤ B)
    : let good := fun v i σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding
    ∀ (hw : ∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter (good v i), ‖σ (lift v i)‖ ≤ W)
    (h : U29TraceBlocks H I A digits ρ t B cap places good Y lift Zpre),
    let T := ↥places × L × (F →ₐ[ℚ] ℂ)
    let State := Fin A × (I × H)
    let d := Fintype.card (sliceData n rows N ℓ)
    let Endpt := EndIndex (rows*ℓ) d
    let weight := u29TraceWeight places good lift
    let c := fun z : T => (z.1,z.2.1,conjEmbedding z.2.2)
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
      (∀ z i b a j col, EntryRange k ((2:ℝ)^k + 2) (blocks z i b a j col)) ∧
      (∀ z i b j col, EntryRange k ((2:ℝ)^k + 2) (P z i b j col)) ∧
      (∀ z i b j col, EntryRange k ((2:ℝ)^k + 2) (Q z i b j col)) ∧
      (∀ z i j, EntryRange k ((2:ℝ)^k + 2) (right z i j)) ∧
      (∀ z i j, EntryRange k ((2:ℝ)^k + 2) (left z i j)) ∧
      (∀ z, EntryRange k ((2:ℝ)^k + 2) (weight z)) ∧
      (∀ z : T, good z.1.val z.2.1 z.2.2 → ‖weight z‖ ≤ W) ∧
      (∀ z : T, ¬good z.1.val z.2.1 z.2.2 → weight z = 0) ∧
      (∀ z : T, ∀ j : SliceSlot n rows N ℓ, good z.1.val z.2.1 z.2.2 →
        (left z * gaugeProduct (M z (sliceWord n rows N ℓ j)) (rows*ℓ) * right z)
          (sliceOutput n rows N ℓ j) (sliceInput n rows N ℓ j) =
            Y z.1.val z.2.1 z.2.2 j.1 j.2) ∧
      (∀ z i b a, blocks (c z) i b a = (blocks z i b a).map (starRingEnd ℂ)) ∧
      (∀ z i b, P (c z) i b = (P z i b).map (starRingEnd ℂ)) ∧
      (∀ z i b, Q (c z) i b = (Q z i b).map (starRingEnd ℂ)) ∧
      (∀ z, left (c z) = (left z).map (starRingEnd ℂ)) ∧
      (∀ z, right (c z) = (right z).map (starRingEnd ℂ)) ∧
      (∀ z, weight (c z) = star (weight z)) ∧
      ∀ x : ChainEntries (rows*ℓ) d t,
        (∑ z : T, weight z * ∏ i, roundChain (M z) (left z) (right z) (x i)) =
          traceVector Zpre ((streamEntries (rows*ℓ) d t).symm x) := by
  intro good hw h
  subst B
  have spare : 2 / (2:ℝ)^k ≤ 2 :=
    div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have changeRange {x : ℂ} (hx : EntryRange digits ((2:ℝ)^k) x) :
      EntryRange k ((2:ℝ)^k + 2) x := by
    have bound : ‖x‖ ≤ (2:ℝ)^k :=
      (le_add_of_nonneg_right (by positivity : 0 ≤ 2 / (2:ℝ)^digits)).trans hx.1
    exact ⟨add_le_add bound spare,bound⟩
  have same : U29TraceBlocks H I A k ρ t ((2:ℝ)^k + 2) cap places good Y lift Zpre := by
    obtain ⟨blocks,change,right,left,hblocks,hrank,habs,hr,hl,read,hsum⟩ := h
    refine ⟨blocks,change,right,left,?_,hrank,habs,?_,?_,read,hsum⟩
    · exact fun z j b a i l => changeRange (hblocks z j b a i l)
    · exact fun z i j => changeRange (hr z i j)
    · exact fun z i j => changeRange (hl z i j)
  exact u29_paired_trace_factors H I A k ρ t ((2:ℝ)^k + 2) cap places reps Y lift Zpre W
    hdis hconj hcap (add_le_add hc spare) hc (add_le_add hwB spare) hwB hw same

#print axioms u29_actual_paired_range
end
end Q484.Unnumbered20
