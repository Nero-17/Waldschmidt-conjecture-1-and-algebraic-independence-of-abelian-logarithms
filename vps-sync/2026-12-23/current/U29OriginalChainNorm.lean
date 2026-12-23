import U29UntruncatedTraceError
import Q484.Upper.PhysicalCard

namespace Q484.Unnumbered20
open Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Q484.MovingCompare
open scoped Classical Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

private theorem originalOp29 {α β : Type} [Fintype α] [Fintype β] {U k : ℕ}
    (A : Matrix α β ℂ) (hc : Fintype.card β ≤ 2^(2*U))
    (h : ∀ i j, ‖A i j‖ ≤ (2:ℝ)^k) :
    ‖A‖ ≤ (2:ℝ)^(2*U+k) := by
  have e := entry_op_error A 0 ((2:ℝ)^k) (by positivity)
    (fun i j => by simpa using h i j)
  rw [sub_zero] at e
  rw [pow_add]
  exact e.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))

private theorem originalProduct29 {κ : Type} [Fintype κ] [DecidableEq κ]
    (M : ℕ → Matrix κ κ ℂ) (R : Matrix κ Unit ℂ) (D : ℝ) (hd : 0 ≤ D)
    (hm : ∀ i, ‖M i‖ ≤ D) (hr : ‖R‖ ≤ D) (n : ℕ) :
    ‖gaugeProduct M n * R‖ ≤ D^(n+1) := by
  induction n with
  | zero => simpa [gaugeProduct] using hr
  | succ n ih =>
    rw [gaugeProduct, Matrix.mul_assoc, pow_succ' D (n+1)]
    exact (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul (hm n) ih (norm_nonneg _) hd)

private theorem originalArray29 {κ : Type} [Fintype κ] [DecidableEq κ]
    {s d U m : ℕ} (hs : s ≤ U) (hd : d ≤ 2^U)
    (M : (Fin s → Fin 2) → ℕ → Matrix κ κ ℂ)
    (L : Matrix (EndIndex s d) κ ℂ) (R : Matrix κ (EndIndex s d) ℂ)
    (hm : ∀ w i, ‖M w i‖ ≤ (2:ℝ)^m)
    (hl : ∀ j, ‖roundLeft L j‖ ≤ (2:ℝ)^m)
    (hr : ∀ j, ‖roundRight R j‖ ≤ (2:ℝ)^m) :
    arrayNorm (roundChain M L R) + 1 ≤ (2:ℝ)^((s+2)*m+5*U+2) := by
  have bound (j : Entry s d) : ‖roundChain M L R j‖ ≤ (2:ℝ)^((s+2)*m) := by
    rw [roundChain_contract, Nat.mul_comm (s+2) m, pow_mul, pow_succ' _ (s+1)]
    have h := originalProduct29 (M (j.1 0)) (roundRight R j) ((2:ℝ)^m)
      (by positivity) (hm _) (hr j) s
    have hn (A : Matrix Unit Unit ℂ) : ‖A () ()‖ ≤ ‖A‖ := by
      simpa using scalar_op_error A 0
    exact (hn _).trans ((Matrix.linfty_opNorm_mul _ _).trans
      (mul_le_mul (hl j) h (norm_nonneg _) (by positivity)))
  have he := arrayNorm_of_uniform_error (roundChain M L R) 0 ((2:ℝ)^((s+2)*m))
    (by positivity) (fun j => by simpa using bound j)
  rw [sub_zero] at he
  have hc : (Fintype.card (Entry s d) : ℝ) ≤ (2:ℝ)^(5*U) := by
    exact_mod_cast physicalEntryCard hs hd
  have hsqrt : Real.sqrt (Fintype.card (Entry s d)) ≤ (2:ℝ)^(5*U) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hc.trans ?_⟩
    exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)
  have ha : arrayNorm (roundChain M L R) ≤ (2:ℝ)^((s+2)*m+5*U) := by
    rw [pow_add, mul_comm]
    exact he.trans (mul_le_mul_of_nonneg_right hsqrt (by positivity))
  have hone : 1 ≤ (2:ℝ)^((s+2)*m+5*U) := one_le_pow₀ (by norm_num)
  rw [pow_add _ _ 2]
  linarith

theorem u29OriginalChainNorm {T H I : Type} [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] {A ρ k U s d : ℕ} {B : ℝ}
    (_hU : 1024 ≤ U) (hs : s ≤ U) (hd : d ≤ 2^U)
    (hdim : Fintype.card (Fin A × (I × H)) + ρ ≤ 2^(2*U))
    (blocks : T → ℕ → Fin 2 → Fin A → Matrix H H ℂ)
    (P : T → ℕ → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) ℂ)
    (Q : T → ℕ → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) ℂ)
    (left : T → Matrix (EndIndex s d) (Fin A × (I × H)) ℂ)
    (right : T → Matrix (Fin A × (I × H)) (EndIndex s d) ℂ)
    (hb : ∀ z i b a j l, EntryRange k B (blocks z i b a j l))
    (hp : ∀ z i b j l, EntryRange k B (P z i b j l))
    (hq : ∀ z i b j l, EntryRange k B (Q z i b j l))
    (hl : ∀ z i j, EntryRange k B (left z i j))
    (hr : ∀ z i j, EntryRange k B (right z i j)) :
    let m := 2*k+5*U+6
    let r := (s+2)*m+5*U+2
    let M := fun z : T => fun w : Fin s → Fin 2 => fun i : ℕ =>
      let b := chainLetter w i
      assignedBlocks (repeatedInput I (blocks z i b)) + P z i b * Q z i b
    ∀ z, arrayNorm (roundChain (M z) (left z) (right z)) + 1 ≤ (2:ℝ)^r := by
  intro m r M z
  have hc : Fintype.card (Fin A × (I × H)) ≤ 2^(2*U) := by omega
  have hρ : Fintype.card (Fin ρ) ≤ 2^(2*U) := by rw [Fintype.card_fin]; omega
  have hu : Fintype.card Unit ≤ 2^(2*U) := by
    simpa using (show (1:ℕ) ≤ 2^(2*U) from one_le_pow₀ (by decide))
  have small : (2:ℝ)^(2*U+k) ≤ (2:ℝ)^m :=
    pow_le_pow_right₀ (by norm_num) (by unfold m; omega)
  apply originalArray29 (m := m) hs hd (M z) (left z) (right z)
  · intro w i
    let b := chainLetter w i
    have hblock : ‖assignedBlocks (repeatedInput I (blocks z i b))‖ ≤ (2:ℝ)^(2*U+k) := by
      apply originalOp29 (k := k) _ hc
      rintro ⟨a₁, i₁, j₁⟩ ⟨a₂, i₂, j₂⟩
      change ‖(if a₁ = a₂ then
        (1 : Matrix I I ℂ) i₁ i₂ * blocks z i b a₁ j₁ j₂ else 0)‖ ≤ (2:ℝ)^k
      by_cases ha : a₁ = a₂
      · rw [if_pos ha, Matrix.one_apply]
        by_cases hi : i₁ = i₂
        · rw [if_pos hi, one_mul]
          exact (hb z i b a₁ j₁ j₂).2
        · rw [if_neg hi, zero_mul, norm_zero]
          positivity
      · rw [if_neg ha, norm_zero]
        positivity
    have p := originalOp29 (k := k) (P z i b) hρ (fun x y => (hp z i b x y).2)
    have q := originalOp29 (k := k) (Q z i b) hc (fun x y => (hq z i b x y).2)
    have prod := (Matrix.linfty_opNorm_mul (P z i b) (Q z i b)).trans (mul_le_mul p q (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans ((add_le_add hblock prod).trans ?_)
    rw [← pow_add]
    have hi : (2:ℝ)^(2*U+k) ≤ (2:ℝ)^(2*U+k+(2*U+k)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    refine (add_le_add hi le_rfl).trans ?_
    rw [← two_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by unfold m; omega)
  · intro j
    exact (originalOp29 (k := k) (roundLeft (left z) j) hc
      (fun _ y => (hl z (j.1 2, j.2 1) y).2)).trans small
  · intro j
    exact (originalOp29 (k := k) (roundRight (right z) j) hu
      (fun x _ => (hr z x (j.1 1, j.2 0)).2)).trans small

#print axioms u29OriginalChainNorm
end
end Q484.Unnumbered20
