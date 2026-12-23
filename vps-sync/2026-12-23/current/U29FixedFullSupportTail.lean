import U29ActualTruncationBudget
import Q484.Tensor.EntryRelabel

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Spectral Q484.Criterion Q484.Upper Q484.Scales Polynomial Filter
open scoped Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private theorem u29_shift_budget {U s m : ℕ} (hu : 1024 ≤ U) (hs : s ≤ U)
    (hsize : U^500 ≤ m) (hm : m ≤ 2^U) :
    let b : ℕ := 2^U
    U^100*(b+s*(b+b)+b)+b ≤ 2^(2*U^2) := by
  intro b
  have h1 : 1 ≤ U := by omega
  have h100 : 1 ≤ U^100 := one_le_pow₀ h1
  have hc : U^100*(2+2*s)+1 ≤ b := by
    calc
      _ ≤ U^100*(2+2*s) + U^100 := add_le_add le_rfl h100
      _ = U^100*(3+2*s) := by ring
      _ ≤ U^100*U^2 := Nat.mul_le_mul_left _ (by nlinarith only [hu, hs])
      _ ≤ U^500 := by rw [← pow_add]; exact Nat.pow_le_pow_right h1 (by decide)
      _ ≤ b := hsize.trans hm
  calc
    _ = (U^100*(2+2*s)+1)*b := by ring
    _ ≤ b*b := Nat.mul_le_mul_right b hc
    _ = 2^(U+U) := (pow_add (2:ℕ) U U).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith only [hu])

/-- The polynomials and their full shifted supports are fixed before the
cutoff. Reindexing the squared error does not filter any real coefficients. -/
theorem u29_fixed_full_support_tail {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k₀ : ℕ} (hk : 0 < k₀) (C₀ : ℕ) :
    ∀ᶠ j in atTop,
    let U := auxU k₀ (seq j)
    let k := (seq j)^C₀
    let b : ℕ := 2^U
    let t := U^100
    ∀ (T H I : Type) [Fintype T] [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
      (s d A ρ : ℕ), s ≤ U → d ≤ 2^U →
      Fintype.card (Fin A × (I × H)) + ρ ≤ 2^(2*U) →
      Fintype.card T ≤ 2^(U^2) →
      let State := Fin A × (I × H)
      let shift := t*(b+s*(b+b)+b)
      let N := shift+b
      ∀ (c : T → Fin s → Fin 2 → Fin A → Matrix H H GaussianInt[X])
        (P : T → Fin s → Fin 2 → Matrix State (Fin ρ) GaussianInt[X])
        (Q : T → Fin s → Fin 2 → Matrix (Fin ρ) State GaussianInt[X])
        (L : T → Matrix (EndIndex s d) State GaussianInt[X])
        (R : T → Matrix State (EndIndex s d) GaussianInt[X])
        (q : T → GaussianInt[X]),
        (∀ z w n, n < s → ∀ x y,
          gaussianMass (assignedStation (c z) (P z) (Q z) w n x y) ≤ assignedDigitMass ρ b k) →
        (∀ z x y, gaussianMass (L z x y) ≤ 2*((b+k+1 : ℕ) : ℝ)) →
        (∀ z x y, gaussianMass (R z x y) ≤ 2*((b+k+1 : ℕ) : ℝ)) →
        (∀ z, gaussianMass (q z) ≤ 2*((b+k+1 : ℕ) : ℝ)) →
        let poly := fun e : ChainEntries s d t =>
          ∑ z, assignedChain (c z) (P z) (Q z) (q z) (L z) (R z) e
        let supp := fun e => gaussianSupport N (poly e)
        let coeffs := fun e => gaussianRealCoeff N (poly e)
        let err := fun e => (∑ i ∈ supp e, (coeffs e i : ℝ) * (2:ℝ)^i) -
          dyadicTrunc (supp e) (coeffs e) (seq j)
        let tail := Real.sqrt ((∑ e, (∑ i ∈ supp e, |(coeffs e i : ℝ)|)^2) /
          (2^(seq j+1))^2)
        Real.sqrt (∑ x : StationStreams s d t, (err (streamEntries s d t x))^2) =
          Real.sqrt (∑ e, (err e)^2) ∧
        Real.sqrt (∑ e, (err e)^2) ≤ tail ∧
        tail ≤ (2:ℝ)^(-((U:ℝ)^380)-2) ∧
        Real.sqrt (∑ x : StationStreams s d t, (err (streamEntries s d t x))^2) ≤
          (2:ℝ)^(-((U:ℝ)^380)-2) := by
  filter_upwards [scale.physical_limit hk, scale.m_top.eventually (Q484.Scales.grid_size hk C₀),
    scale.m_top.eventually (Q484.Scales.grid_size hk 1)] with j lim hkg hmg
  intro U k b t T H I ftT ftH deH ftI deI s d A ρ hs hd width choices
    State shift N c P Q L R q hS hL hR hq poly supp coeffs err tail
  have hu : 1024 ≤ U := lim.1
  have hsize : U^500 ≤ seq j := lim.2.1
  have hm : seq j ≤ 2^U := by simpa only [pow_one] using hmg
  have hn : N ≤ 2^(2*U^2) := u29_shift_budget hu hs hsize hm
  have hsq : U ≤ U^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
  have widen : (2:ℕ)^(2*U) ≤ 2^(2*U^2) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 hsq)
  have hw : Fintype.card (Fin A × (I × H)) ≤ 2^(2*U^2) :=
    (Nat.le_add_right _ _).trans (width.trans widen)
  have hρ : ρ ≤ 2^(2*U^2) := (Nat.le_add_left _ _).trans (width.trans widen)
  have hT : Fintype.card T ≤ 2^(2*U^2) :=
    choices.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : b ≤ 2^(2*U^2) := Nat.pow_le_pow_right (by decide) (by omega : U ≤ 2*U^2)
  have hku : k ≤ b := hkg
  have cut : 5*U*t + 2*(2*U^2) + 6 + (5*(2*U^2)+6)*(s+2)*t + U^380 ≤ seq j := by
    have pos : 0 < 4*U^102 := by
      have : 0 < U := by omega
      positivity
    exact (Nat.le_mul_of_pos_right _ pos).trans (physical_cut hu hs hsize)
  have bound := physicalMass (fun _ : T => ρ) (L := 2*U^2) (J := 5*U*t) (s := s) (t := t)
    (U := U) hT hw (fun _ => hρ) hn hb (hku.trans hb) (physicalChainCard t hs hd) cut
  have eq : N-t*(b+s*(b+b)+b) = b := Nat.add_sub_cancel_left shift b
  have mass := assignedMass (A:=fun _ : T => A) (ρ:=fun _ => ρ)
    (I:=fun _ => I) (H:=fun _ => H) (t:=t) c P Q L R q (fun _ => b) (fun _ => k)
    (fun _ => 2*((N-t*(b+s*(b+b)+b)+k+1 : ℕ) : ℝ)) hS hL hR
    (fun z => by rw [eq]; exact hq z)
  have htail : tail ≤ (2:ℝ)^(-((U:ℝ)^380)-2) :=
    (gaussianMass_truncation poly N (seq j) _
      (fun e => (gaussianReal_mass N (poly e)).trans (mass e))).trans bound
  have he : Real.sqrt (∑ e, (err e)^2) ≤ tail :=
    Real.sqrt_le_sqrt (dyadicTrunc_frobenius_sq Finset.univ supp coeffs (seq j))
  have reindex := congrArg Real.sqrt ((streamEntries s d t).sum_comp (fun e => (err e)^2))
  exact ⟨reindex,he,htail,reindex.le.trans (he.trans htail)⟩

#print axioms u29_fixed_full_support_tail
end Q484.Unnumbered20
