import U29ActualTraceRoundRead
import Q484.MovingCompare.RoundSigns
namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Q484.Scales
open Q484.Local Q484.Division Q484.Compression Q484.MovingCompare NumberField
open scoped NumberField Classical
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section

section
variable {T α β : Type} (r : T → Prop) (c : T → T)
private def paired29 (f : T → Matrix α β ℂ) (z : T) : Matrix α β ℂ :=
  if r z then f z else if r (c z) then (f (c z)).map (roundSign false) else 0

private theorem keep29 (f : T → Matrix α β ℂ) {z : T} (hz : r z) :
    paired29 r c f z = f z := if_pos hz

private theorem equiv29 (hc : Function.Involutive c) (sep : ∀ z, r z → ¬r (c z))
    (f : T → Matrix α β ℂ) (z : T) :
    paired29 r c f (c z) = (paired29 r c f z).map (roundSign false) := by
  by_cases hz : r z
  · simp only [paired29,hc z,hz,sep z hz,if_false,if_true]
  by_cases h : r (c z)
  · rw [keep29 r c f h]
    unfold paired29
    rw [if_neg hz, if_pos h]
    ext i j
    exact (star_star (f (c z) i j)).symm
  · simp only [paired29,hc z,hz,h,if_false]
    ext i j
    simp only [Matrix.map_apply,Matrix.zero_apply,map_zero]

private theorem range29 {digits : ℕ} {B : ℝ} (zero : EntryRange digits B 0)
    (f : T → Matrix α β ℂ) (hf : ∀ z i j, EntryRange digits B (f z i j))
    (z : T) (i : α) (j : β) : EntryRange digits B (paired29 r c f z i j) := by
  unfold paired29
  split
  · exact hf z i j
  split
  · simpa only [Matrix.map_apply,EntryRange,roundSign_norm] using hf (c z) i j
  · exact zero
end

private theorem slot29 {κ : Type} [Fintype κ] [DecidableEq κ]
    (n rows N ℓ : ℕ) (M : (Fin (rows*ℓ) → Fin 2) → ℕ → Matrix κ κ ℂ)
    (left : Matrix (EndIndex (rows*ℓ) (Fintype.card (sliceData n rows N ℓ))) κ ℂ)
    (right : Matrix κ (EndIndex (rows*ℓ) (Fintype.card (sliceData n rows N ℓ))) ℂ)
    (j : Entry (rows*ℓ) (Fintype.card (sliceData n rows N ℓ))) :
    let z := sliceCoords n rows N ℓ j
    let a : SliceSlot n rows N ℓ := ((z.1,z.2.1),z.2.2)
    roundChain M left right j =
      (left * gaugeProduct (M (sliceWord n rows N ℓ a)) (rows*ℓ) * right)
        (sliceOutput n rows N ℓ a) (sliceInput n rows N ℓ a) := by
  intro z a
  simp only [roundChain,a,z,sliceWord,sliceInput,sliceOutput,sliceCoords,
    Equiv.coe_fn_mk,Equiv.symm_apply_apply,Equiv.apply_symm_apply]

variable {F L : Type} [Field F] [NumberField F] [Fintype L]
    (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {n rows N ℓ : ℕ} (A digits ρ t : ℕ) (B cap : ℝ)
    (places : Finset (Ideal (𝓞 F)))
    (reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n rows N ℓ ℂ)
    (lift : Ideal (𝓞 F) → L → F)
    (Zpre : StationStreams (rows*ℓ) (Fintype.card (sliceData n rows N ℓ)) t → ℝ)

theorem u29_paired_trace_factors (W : ℝ)
    (hdis : ∀ v ∈ places, ∀ i, Disjoint (reps v i) ((reps v i).image conjEmbedding))
    (hconj : ∀ v i σ a b, Y v i (conjEmbedding σ) a b = star (Y v i σ a b))
    (hcap : 1 ≤ cap) (hB : cap + 2 / (2:ℝ)^digits ≤ B) (hd : cap ≤ 2^digits)
    (hWB : W + 2 / (2:ℝ)^digits ≤ B) (hWd : W ≤ 2^digits)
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
      (∀ z i b a, blocks (c z) i b a = (blocks z i b a).map (starRingEnd ℂ)) ∧
      (∀ z i b, P (c z) i b = (P z i b).map (starRingEnd ℂ)) ∧
      (∀ z i b, Q (c z) i b = (Q z i b).map (starRingEnd ℂ)) ∧
      (∀ z, left (c z) = (left z).map (starRingEnd ℂ)) ∧
      (∀ z, right (c z) = (right z).map (starRingEnd ℂ)) ∧
      (∀ z, weight (c z) = star (weight z)) ∧
      ∀ x : ChainEntries (rows*ℓ) d t,
        (∑ z : T, weight z * ∏ i, roundChain (M z) (left z) (right z) (x i)) =
          traceVector Zpre ((streamEntries (rows*ℓ) d t).symm x) := by
  intro good hw h T State d Endpt weight c
  obtain ⟨C₀,Δ₀,R₀,L₀,P₀,Q₀,_,bC,bP,bQ,bR,bL,bW,goodW,badW,read₀,sum₀⟩ :=
    u29_actual_trace_round_read H I A digits ρ t B cap places good Y lift Zpre W
      hcap hB hd hWB hWd hw h
  let r := fun z : T => z.2.2 ∈ reps z.1.val z.2.1
  have invol : Function.Involutive c := by
    rintro ⟨v,i,σ⟩
    simp only [c,conjEmbedding_twice]
  have sep (z : T) (hz : r z) : ¬ r (c z) := by
    intro hc
    exact Finset.disjoint_left.mp (hdis z.1.val z.1.property z.2.1)
      hc (Finset.mem_image_of_mem conjEmbedding hz)
  have splitGood (z : T) : good z.1.val z.2.1 z.2.2 ↔ r z ∨ r (c z) := by
    rw [show good z.1.val z.2.1 z.2.2 =
      (z.2.2 ∈ reps z.1.val z.2.1 ∪ (reps z.1.val z.2.1).image conjEmbedding) from rfl,
      Finset.mem_union]
    apply or_congr Iff.rfl
    constructor
    · intro hm
      obtain ⟨σ,hσ,he⟩ := Finset.mem_image.mp hm
      change conjEmbedding z.2.2 ∈ reps z.1.val z.2.1
      rw [← he,conjEmbedding_twice]
      exact hσ
    · intro hm
      exact Finset.mem_image.mpr ⟨conjEmbedding z.2.2,hm,conjEmbedding_twice _⟩
  have weightC (z : T) : weight (c z) = star (weight z) := by
    have iff : good (c z).1.val (c z).2.1 (c z).2.2 ↔ good z.1.val z.2.1 z.2.2 := by
      rw [splitGood,splitGood,invol z,or_comm]
    unfold weight u29TraceWeight
    by_cases hg : good z.1.val z.2.1 z.2.2
    · rw [if_pos (iff.mpr hg),if_pos hg]
      exact conjEmbedding_apply _ _
    · rw [if_neg (mt iff.mp hg),if_neg hg,star_zero]
  let C := fun z i b a => paired29 r c (fun u => C₀ u i b a) z
  let P := fun z i b => paired29 r c (fun u => P₀ u i b) z
  let Q := fun z i b => paired29 r c (fun u => Q₀ u i b) z
  let left := paired29 r c L₀
  let right := paired29 r c R₀
  have eC (z : T) (i b a) : C (c z) i b a = (C z i b a).map (roundSign false) :=
    equiv29 r c invol sep (fun u => C₀ u i b a) z
  have eP (z : T) (i b) : P (c z) i b = (P z i b).map (roundSign false) :=
    equiv29 r c invol sep (fun u => P₀ u i b) z
  have eQ (z : T) (i b) : Q (c z) i b = (Q z i b).map (roundSign false) :=
    equiv29 r c invol sep (fun u => Q₀ u i b) z
  have eL (z : T) : left (c z) = (left z).map (roundSign false) :=
    equiv29 r c invol sep L₀ z
  have eR (z : T) : right (c z) = (right z).map (roundSign false) :=
    equiv29 r c invol sep R₀ z
  have zero : EntryRange digits B 0 :=
    entryRange_of_bound (by rw [norm_zero]; exact zero_le_one.trans hcap) hB hd
  refine ⟨C,fun z i b => P z i b * Q z i b,right,left,P,Q,?_⟩
  intro M
  let M₀ := fun z : T => fun w : Fin (rows*ℓ) → Fin 2 => fun i : ℕ =>
    let b := chainLetter w i
    assignedBlocks (repeatedInput I (C₀ z i b)) + P₀ z i b * Q₀ z i b
  have eM (z : T) (w : Fin (rows*ℓ) → Fin 2) :
      M (c z) w = fun i => (M z w i).map (roundSign false) := by
    funext i
    let b := chainLetter w i
    have ec : C (c z) i b = fun a => (C z i b a).map (roundSign false) :=
      funext (eC z i b)
    change assignedBlocks (repeatedInput I (C (c z) i b)) + P (c z) i b * Q (c z) i b = _
    rw [ec,eP,eQ]
    exact (roundSign_assigned (I:=I) (fun z => C z i b) (fun z => P z i b)
      (fun z => Q z i b) (z,false)).symm
  let val := fun (z : T) (j : SliceSlot n rows N ℓ) =>
    (left z * gaugeProduct (M z (sliceWord n rows N ℓ j)) (rows*ℓ) * right z)
      (sliceOutput n rows N ℓ j) (sliceInput n rows N ℓ j)
  have onRep (z : T) (j : SliceSlot n rows N ℓ) (hz : r z) :
      val z j = Y z.1.val z.2.1 z.2.2 j.1 j.2 := by
    have em : M z = M₀ z := by
      funext w i
      simp only [M,M₀,C,P,Q,paired29,hz,if_true]
    unfold val
    rw [em,show left z = L₀ z from keep29 r c L₀ hz,
      show right z = R₀ z from keep29 r c R₀ hz]
    exact read₀ z j ((splitGood z).mpr (.inl hz))
  have ev (z : T) (j : SliceSlot n rows N ℓ) : val (c z) j = star (val z j) := by
    unfold val
    rw [eL,eM,eR,← roundSign_product,← roundSign_mul,← roundSign_mul]
    rfl
  have read (z : T) (j : SliceSlot n rows N ℓ) (hz : good z.1.val z.2.1 z.2.2) :
      val z j = Y z.1.val z.2.1 z.2.2 j.1 j.2 := by
    rcases (splitGood z).mp hz with hr|hr
    · exact onRep z j hr
    · have hc := onRep (c z) j hr
      rw [ev] at hc
      change star (val z j) = Y z.1.val z.2.1 (conjEmbedding z.2.2) j.1 j.2 at hc
      rw [hconj] at hc
      exact star_injective hc
  refine ⟨fun _ _ _ => rfl,?_,?_,?_,?_,?_,bW,goodW,badW,read,eC,eP,eQ,eL,eR,weightC,?_⟩
  · exact fun z i b a => range29 r c zero (fun u => C₀ u i b a) (fun u => bC u i b a) z
  · exact fun z i b => range29 r c zero (fun u => P₀ u i b) (fun u => bP u i b) z
  · exact fun z i b => range29 r c zero (fun u => Q₀ u i b) (fun u => bQ u i b) z
  · exact range29 r c zero R₀ bR
  · exact range29 r c zero L₀ bL
  intro x
  refine Eq.trans ?_ (sum₀ x)
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : good z.1.val z.2.1 z.2.2
  · apply congrArg (fun q : ℂ => weight z * q)
    refine Finset.prod_congr rfl fun i _ => ?_
    let p := sliceCoords n rows N ℓ (x i)
    let j : SliceSlot n rows N ℓ := ((p.1,p.2.1),p.2.2)
    exact (slot29 n rows N ℓ (M z) (left z) (right z) (x i)).trans
      ((read z j hz).trans ((read₀ z j hz).symm.trans
        (slot29 n rows N ℓ (M₀ z) (L₀ z) (R₀ z) (x i)).symm))
  · change weight z * _ = weight z * _
    have hwz : weight z = 0 := badW z hz
    rw [hwz,zero_mul,zero_mul]

#print axioms u29_paired_trace_factors
end
end Q484.Unnumbered20
