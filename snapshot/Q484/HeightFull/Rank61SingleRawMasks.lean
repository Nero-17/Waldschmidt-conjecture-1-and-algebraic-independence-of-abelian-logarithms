import Q484.HeightFull.Rank61SingleReceive
import Q484.HeightFull.Rank61SingleArchMerge
import Q484.SignedFull.DirectPsiOrbitWindowMasks
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Local Q484.JointCrystal Q484.Division
open Q484.Height.MarkedProjection NumberField IsDedekindDomain Finset
open scoped NumberField Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem rank61SingleRawMasks {I J F K V T : Type} [Fintype I] [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra K F] {N d D m : ℕ} [NeZero N]
    (idx : Fin D ≃ Col I J) (e : Fin d ≃ SingleCol I J)
    (t : Fin (m^2) ↪ ZMod N × ZMod N) (p : ℕ) [Fact p.Prime]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {L : T → Type} (ok : (Fin D → ZMod N) → Prop)
    (vals : (Fin D → ZMod N) → Values (F:=F) L)
    (raw : (Fin D → ZMod N) → V → F)
    (sub : ∀ y, ok y → ∀ j, ∃ k, ratio (point (ok y) (vals y)) k = raw y j)
    (b : FinitePlace F → ℝ) (U A : ℝ) (c₀ c₁ c₂ : ℕ) :
    let recv := receivingPlaces F place
    let coord := fun y => ratio (point (ok y) (vals y))
    let lift := fun x : Fin d → ZMod N => x ∘ e.symm ∘ collapseCol ∘ idx
    let sample := univ.map (rank61SingleSample e t)
    let pt := fun y => if ok (lift y) then raw (lift y) else 0
    (∀ (v : ↥recv) x, (sample.filter fun y =>
      ¬ ∀ i, v.val (coord (lift (x+y)) i) ≤ Real.exp (receivingCost p U v.val)).card ≤ c₀) →
    (∀ v ∉ recv, ∀ x, (sample.filter fun y =>
      ¬ ∀ i, v (coord (lift (x+y)) i) ≤ Real.exp (b v)).card ≤ c₁) →
    (∃ arch : InfinitePlace F → (Fin D → ZMod N) → Prop,
      (∀ w x, (sample.filter fun y => ¬ arch w (lift (x+y))).card ≤ c₂) ∧
      ∀ w y, arch w y → ∀ i, ‖w.embedding (coord y i)‖ ≤ Real.exp A) →
    ∃ (bad : FinitePlace F → Finset (Fin d → ZMod N)) (bad' : InfinitePlace F → Finset (Fin d → ZMod N)),
      (∀ v x, (sample.filter fun y => x+y ∈ bad v).card ≤ if v ∈ recv then c₀ else c₁) ∧
      (∀ v x, (sample.filter fun y => x+y ∈ bad' v).card ≤ c₂) ∧
      (∀ (v : ↥recv) y, y ∉ bad v.val → ∀ j,
        ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm v)) (pt y j)‖ ≤ Real.exp U) ∧
      (∀ v ∉ recv, ∀ y, y ∉ bad v → ∀ j, v (pt y j) ≤ Real.exp (b v)) ∧
      (∀ (w : InfinitePlace F) y, y ∉ bad' w → ∀ j, ‖w.embedding (pt y j)‖ ≤ Real.exp A) := by
  intro recv coord lift sample pt hr hf ha
  obtain ⟨arch,count,hab⟩ := ha
  let B := fun v : FinitePlace F => if v ∈ recv then receivingCost p U v else b v
  let bad := fun v : FinitePlace F => univ.filter fun y => ¬ ∀ i, v (coord (lift y) i) ≤ Real.exp (B v)
  let bad' := fun w : InfinitePlace F => univ.filter fun y => ¬ arch w (lift y)
  have fin (v : FinitePlace F) (y) (hy : y ∉ bad v) (j : V) : v (pt y j) ≤ Real.exp (B v) := by
    have h : ∀ i, v (coord (lift y) i) ≤ Real.exp (B v) := by
      by_contra hn
      exact hy (mem_filter.mpr ⟨mem_univ _,hn⟩)
    by_cases ho : ok (lift y)
    · obtain ⟨i,hi⟩ := sub _ ho j
      simpa only [pt,coord,hi,ho,↓reduceIte] using h i
    · simp [pt,ho,(Real.exp_pos _).le]
  refine ⟨bad,bad',?_,?_,?_,?_,?_⟩
  · intro v x
    by_cases hv : v ∈ recv
    · rw [if_pos hv]
      refine le_trans (card_le_card ?_) (hr ⟨v,hv⟩ x)
      intro y hy
      obtain ⟨hu,hm⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hu,by simpa only [B,hv,↓reduceIte] using (mem_filter.mp hm).2⟩
    · rw [if_neg hv]
      refine le_trans (card_le_card ?_) (hf v hv x)
      intro y hy
      obtain ⟨hu,hm⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hu,by simpa only [B,hv,↓reduceIte] using (mem_filter.mp hm).2⟩
  · intro v x
    refine le_trans (card_le_card ?_) (count v x)
    intro y hy
    obtain ⟨hu,hm⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hu,(mem_filter.mp hm).2⟩
  · intro v y hy j
    apply psiChainNodeRecv p place v
    simpa only [B,v.property,↓reduceIte] using fin v.val y hy j
  · intro v hv y hy j
    simpa only [B,hv,↓reduceIte] using fin v y hy j
  · intro w y hy j
    have h : arch w (lift y) := by
      by_contra hn
      exact hy (mem_filter.mpr ⟨mem_univ _,hn⟩)
    by_cases ho : ok (lift y)
    · obtain ⟨i,hi⟩ := sub _ ho j
      simpa only [pt,coord,hi,ho,↓reduceIte] using hab w _ h i
    · simp [pt,ho,(Real.exp_pos _).le]

#print axioms rank61SingleRawMasks
end Q484.Signed.Direct