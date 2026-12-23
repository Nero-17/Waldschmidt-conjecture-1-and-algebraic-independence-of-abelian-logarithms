import U29ActualTraceBlocks
import U29ActualPairedRange
import U29InvolutiveEncoding

namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Q484.Scales
open Q484.Local Q484.Division Q484.Compression Q484.MovingCompare NumberField IsDedekindDomain Filter
open scoped NumberField Classical
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
noncomputable section

-- Only destruct the long conjunctions at propositional types. In the
-- applications the station and matrix data stay behind a single local proof.
private theorem appendSymmetry29 {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 extra : Prop}
    (h : p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 ∧ p13 ∧ p14 ∧ p15 ∧ p16 ∧ p17)
    (finish : p11 → p12 → p13 → p14 → p15 → p16 → extra) :
    p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7 ∧ p8 ∧ p9 ∧ p10 ∧ p11 ∧ p12 ∧ p13 ∧ p14 ∧ p15 ∧ p16 ∧ p17 ∧ extra := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, finish h11 h12 h13 h14 h15 h16⟩

variable {F L : Type} [Field F] [NumberField F] [Fintype L]
    (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {n rows N ℓ : ℕ} (A digits ρ t : ℕ)
    (places : Finset (Ideal (𝓞 F)))
    (reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n rows N ℓ ℂ)
    (lift : Ideal (𝓞 F) → L → F)
    (Zpre : StationStreams (rows*ℓ) (Fintype.card (sliceData n rows N ℓ)) t → ℝ)

/-- One encoding function for the full family, including all zero weights. -/
def U29ConjugateExpansion (k : ℕ) (W : ℝ) : Prop :=
    let good := fun v i σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding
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
      (∀ x : ChainEntries (rows*ℓ) d t,
        (∑ z : T, weight z * ∏ i, roundChain (M z) (left z) (right z) (x i)) =
          traceVector Zpre ((streamEntries (rows*ℓ) d t).symm x)) ∧
      encodedFamily29 (s:=rows*ℓ) (d:=d) (t:=t) c digits k blocks P Q left right weight

theorem pairedEncoding29 (k : ℕ) (W cap : ℝ)
    (hdis : ∀ v ∈ places, ∀ i, Disjoint (reps v i) ((reps v i).image conjEmbedding))
    (hconj : ∀ v i σ a b, Y v i (conjEmbedding σ) a b = star (Y v i σ a b))
    (hc : 1 ≤ cap) (hcB : cap ≤ (2:ℝ)^k) (hwB : W ≤ (2:ℝ)^k) :
    let good := fun v i σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding
    (∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter (good v i), ‖σ (lift v i)‖ ≤ W) →
    U29TraceBlocks H I A digits ρ t ((2:ℝ)^k) cap places good Y lift Zpre →
    U29ConjugateExpansion H I A digits ρ t places reps Y lift Zpre k W := by
  intro good hw raw
  have family :=
    u29_actual_paired_range H I A digits ρ t ((2:ℝ)^k) cap places reps Y lift Zpre
      k W rfl hdis hconj hc hcB hwB hw raw
  unfold U29ConjugateExpansion
  intro g T State d Endpt weight c
  have inv : Function.Involutive c := by
    rintro ⟨v,i,σ⟩
    simp only [c,conjEmbedding_twice]
  refine Exists.imp (fun blocks h₁ => ?_) family
  refine Exists.imp (fun change h₂ => ?_) h₁
  refine Exists.imp (fun right h₃ => ?_) h₂
  refine Exists.imp (fun left h₄ => ?_) h₃
  refine Exists.imp (fun P h₅ => ?_) h₄
  refine Exists.imp (fun Q paired => ?_) h₅
  intro M
  exact appendSymmetry29 paired
    (encodeFamily29 (T:=T) (I:=I) (H:=H) (A:=A) (ρ:=ρ) (s:=rows*ℓ) (d:=d) (t:=t)
      c digits k blocks P Q left right weight inv)

#print axioms U29ConjugateExpansion
#print axioms pairedEncoding29
end
end Q484.Unnumbered20
