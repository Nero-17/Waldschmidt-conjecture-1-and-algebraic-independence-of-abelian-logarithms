import Q484.HeightFull.ChosenGridFee
import Q484.HeightFull.ActiveShiftRank
import Q484.CompareFull.LocalModelEval
namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Smooth Q484.Spectral Q484.Local Q484.Mixed Q484.Tensor Q484.MovingCompare MvPolynomial
set_option maxHeartbeats 2000000

variable {X F V : Type} [Fintype X] [DecidableEq X] [Field F]

theorem streamGridFee {c s₀ deleted : ℕ} {R : ℝ} (hR : 0 < R)
    (T lift : Matrix X X F) (π : Equiv.Perm X)
    (bad : Finset X) (hbad : bad.card ≤ deleted)
    (ht : ((1-T).rank:ℝ)*R^31 ≤ (Fintype.card X:ℝ)*(2*(s₀:ℝ)))
    (hl : (lift.rank:ℝ)*R^31 ≤ (deleted:ℝ)*R^31 + (Fintype.card X:ℝ)*(2*(c:ℝ)+2*(s₀:ℝ)))
    (hd : (deleted:ℝ)*R^31 ≤ Fintype.card X)
    (hc : 2+2*(c:ℝ)+4*(s₀:ℝ) ≤ R)
    (op : Matrix X X (MvPolynomial V F)) (τ : MvPolynomial V F →+* F) :
    let corr := waveShear π T
    let err := (eraseRows bad op * corr.map (C : F →+* MvPolynomial V F) + lift.map C).map τ - op.map τ
    (err.rank:ℝ) ≤ 1*(R^30)⁻¹*Fintype.card X := by
  intro corr err
  have he : 1-waveShear π T = (1-T).submatrix π π := by
    ext i j : 1
    simp only [waveShear,Matrix.sub_apply,Matrix.submatrix_apply,Matrix.one_apply,
      Equiv.apply_eq_iff_eq]
  have hr : ((eraseRows bad op).map τ - op.map τ).rank ≤ deleted := by
    refine le_trans (rank_rows bad _ ?_) hbad
    intro i hi j
    simp [eraseRows,hi]
  have hh : err.rank ≤ (1-waveShear π T).rank + lift.rank + deleted := by
    let B := (eraseRows bad op).map τ
    rw [show err = (err + op.map τ - B) + (B - op.map τ) by abel]
    refine (rankSumBound _ _).trans (Nat.add_le_add ?_ hr)
    unfold err
    rw [sub_add_cancel]
    exact physicalCorrectionRank _ _ _ _
  rw [he,Matrix.rank_submatrix] at hh
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hh) (pow_nonneg hR.le 31)
  simp only [Nat.cast_add] at h
  rw [one_mul, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hR
  rw [mul_assoc,← pow_succ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (Fintype.card X)))
  refine h.trans ?_
  rw [add_mul, add_mul]
  refine (add_le_add (add_le_add ht hl) hd).trans ?_
  rw [← add_assoc]
  linarith only [hd]

open Q484.CompareFull Q484.Corners Q484.Compression Q484.General Q484.TraceNext
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
theorem streamModelFee {k d N : ℕ} [NeZero N] {β G K Vars : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (op : BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (w : (Fin k → Fin d) → MvPolynomial Vars K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)

    (y : Vars → K) {c deleted : ℕ} {R : ℝ} (hR : 0 < R)
    (T : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (π : Equiv.Perm (JetIndex d J₀ × G))
    (bad : BoundedFrequency d m → Finset (JetIndex d J₀ × G))
    (lift : BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (hbad : ∀ u, (bad u).card ≤ deleted)
    (ht : ((1-T).rank:ℝ)*R^31 ≤ (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(0:ℝ)))
    (hl : ∀ u, ((lift u).rank:ℝ)*R^31 ≤ (deleted:ℝ)*R^31 +
      (Fintype.card (JetIndex d J₀ × G):ℝ)*(2*(c:ℝ)+2*(0:ℝ)))
    (hd : (deleted:ℝ)*R^31 ≤ Fintype.card (JetIndex d J₀ × G))
    (hc : 2+2*(c:ℝ) ≤ R) :
    let repl := fun u => eraseRows (bad u) (op u) * (waveShear π T).map
      (C : K →+* MvPolynomial Vars K) + (lift u).map C
    let Rows := Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
    ∀ a, ((modelReplacement P full m J J₀ (fun _ => repl) w χ ζ q a).map (eval y) -
      (modelReplacement P full m J J₀ (fun _ => op) w χ ζ q a).map (eval y)).rank ≤
      ⌊(Fintype.card Rows:ℝ)/R^30⌋₊ := by
  intro repl Rows a
  rw [modelReplacement_eval,modelReplacement_eval]
  cases a with
  | inr z => simp [singleLetters]
  | inl z =>
    simp only [singleLetters,Sum.elim_inl]
    have h := streamGridFee (s₀:=0) (c:=c) hR T (lift z.2) π (bad z.2) (hbad z.2)
      (by simpa using ht) (by simpa using hl z.2) hd (by simpa using hc) (op z.2) (eval y)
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
#print axioms streamModelFee
end Q484.HeightGrid
