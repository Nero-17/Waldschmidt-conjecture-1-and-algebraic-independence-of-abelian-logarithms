import Q484.SingleCrystal.DyadicStreamFee
namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Smooth Q484.Spectral Q484.Local Q484.Mixed Q484.Tensor Q484.MovingCompare MvPolynomial
set_option maxHeartbeats 2000000

open Q484.CompareFull Q484.Corners Q484.Compression Q484.General Q484.TraceNext
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
theorem pairMaskCommonN7 {k d N : ℕ} [NeZero N] {β G K Vars : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (op : BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (w : (Fin k → Fin d) → MvPolynomial Vars K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)

    (y : Vars → K) {c : ℕ} {R : ℝ} (hR : 0 < R)
    (T : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (π : Equiv.Perm (JetIndex d J₀ × G))
    (mask : BoundedFrequency d m → Finset G)
    (lift : BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (bound : ∀ u, ((mask u).card:ℝ)*R^31 ≤ Fintype.card G)
    (ht : ((1-T).rank:ℝ)*R^31 ≤ (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(0:ℝ)))
    (hl : ∀ u, ((lift u).rank:ℝ)*R^31 ≤ ((⌊(Fintype.card (JetIndex d J₀ × G):ℝ)/R^31⌋₊:ℕ):ℝ)*R^31 +
      (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(c:ℝ)+2*(0:ℝ)))
    (hc : 2+2*(c:ℝ) ≤ R) :
    let repl := fun u => eraseRows (Finset.univ ×ˢ mask u) (op u) * (waveShear π T).map
      (C : K →+* MvPolynomial Vars K) + (lift u).map C
    let Rows := Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
    ∀ a, ((modelReplacement P full m J J₀ (fun _ => repl) w χ ζ q a).map (eval y) -
      (modelReplacement P full m J J₀ (fun _ => op) w χ ζ q a).map (eval y)).rank ≤
      ⌊(Fintype.card Rows:ℝ)/R^30⌋₊ := by

  refine streamModelFee (c:=c) P full m J J₀ op w χ ζ q y hR T π
    (fun u => Finset.univ ×ˢ mask u) lift ?_ ht hl ?_ hc
  · intro u
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity), Finset.card_product, Finset.card_univ,
      Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound u) (by positivity)
  · rw [← le_div_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)

#print axioms pairMaskCommonN7
end Q484.HeightGrid
