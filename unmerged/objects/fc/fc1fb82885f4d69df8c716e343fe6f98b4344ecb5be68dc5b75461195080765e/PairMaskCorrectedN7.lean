import Q484.SingleCrystal.DyadicStreamFee
namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Smooth Q484.Spectral Q484.Local Q484.Mixed Q484.Tensor Q484.MovingCompare MvPolynomial
set_option maxHeartbeats 2000000

open Q484.CompareFull Q484.Corners Q484.Compression Q484.General Q484.TraceNext
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
theorem pairMaskCorrectedN7 {k d N : ℕ} [NeZero N] {β G K Vars : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (op : BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (w : (Fin k → Fin d) → MvPolynomial Vars K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)

    (y : Vars → K) {c s₀ : ℕ} {R : ℝ} (hR : 0 < R)
    (T : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (π : Equiv.Perm (JetIndex d J₀ × G))
    (mask : BoundedFrequency d m → Finset G)
    (lift : BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (bound : ∀ u, ((mask u).card:ℝ)*R^31 ≤ Fintype.card G)
    (ht : ((1-T).rank:ℝ)*R^31 ≤ (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(s₀:ℝ)))
    (hl : ∀ u, ((lift u).rank:ℝ)*R^31 ≤ ((⌊(Fintype.card (JetIndex d J₀ × G):ℝ)/R^31⌋₊:ℕ):ℝ)*R^31 +
      (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(c:ℝ)+2*(s₀:ℝ)))
    (hc : 2+2*(c:ℝ)+4*(s₀:ℝ) ≤ R) :
    let repl := fun u => eraseRows (Finset.univ ×ˢ mask u) (op u) * (waveShear π T).map
      (C : K →+* MvPolynomial Vars K) + (lift u).map C
    let Rows := Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
    ∀ a, ((modelReplacement P full m J J₀ (fun _ => repl) w χ ζ q a).map (eval y) -
      (modelReplacement P full m J J₀ (fun _ => op) w χ ζ q a).map (eval y)).rank ≤
      ⌊(Fintype.card Rows:ℝ)/R^30⌋₊ := by

  have hbad (u : BoundedFrequency d m) :
      (Finset.univ (α := JetIndex d J₀) ×ˢ mask u).card ≤
        ⌊(Fintype.card (JetIndex d J₀ × G):ℝ)/R^31⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity), Finset.card_product, Finset.card_univ,
      Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound u) (by positivity)
  have hd : ((⌊(Fintype.card (JetIndex d J₀ × G):ℝ)/R^31⌋₊:ℕ):ℝ)*R^31 ≤
      Fintype.card (JetIndex d J₀ × G) := by
    rw [← le_div_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  intro repl Rows a
  rw [modelReplacement_eval,modelReplacement_eval]
  cases a with
  | inr z => simp [singleLetters]
  | inl z =>
    simp only [singleLetters,Sum.elim_inl]
    have h := streamGridFee (s₀:=s₀) (c:=c) hR T (lift z.2) π (Finset.univ ×ˢ mask z.2) (hbad z.2)
      ht (hl z.2) hd hc (op z.2) (eval y)
    let M := (repl z.2).map (eval y) - (op z.2).map (eval y)
    have hM : (M.rank:ℝ)*R^30 ≤ (Fintype.card (JetIndex d J₀ × G):ℝ)*1 := by
      rw [mul_one,← le_div_iff₀ (by positivity)]
      simpa only [one_mul,inv_mul_eq_div] using h
    have eq : fieldOriginalShift (RetainedBox full m J) (Subtype P) z.1 ((repl z.2).map (eval y)) -
        fieldOriginalShift (RetainedBox full m J) (Subtype P) z.1 ((op z.2).map (eval y)) =
        fieldOriginalShift (RetainedBox full m J) (Subtype P) z.1 M := by
      ext i j : 1
      simp only [fieldOriginalShift,Matrix.sub_apply,Matrix.of_apply,M]
      split_ifs <;> simp
    rw [eq]
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity)]
    simpa only [mul_one] using activeShiftRank (RetainedBox full m J) (Subtype P) z.1 M
      (by positivity : 0 ≤ R^30) hM
#print axioms pairMaskCorrectedN7
end Q484.HeightGrid

