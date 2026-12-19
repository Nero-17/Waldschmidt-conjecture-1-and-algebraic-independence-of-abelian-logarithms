import Q484.SignedFull.MarkedFamilyRaw
namespace Q484.Signed
open Q484.HeightGrid Q484.Upper Q484.Quant Q484.MovingCompare
open Q484.General Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s : ℕ}
    {X : Type} [Fintype X] [DecidableEq X] {Ξ : Type}
    {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {x : ℝ}
    {Z : Ξ → Matrix X X K} {digits : Fin (m*s) × Bool → ℤ → List Ξ}

private theorem letter_sum_bound (f : Ξ → ℕ) (b : ℕ) (l : List Ξ)
    (h : ∀ a ∈ l, f a ≤ b) : (l.map f).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun k hk => h k (List.mem_cons_of_mem _ hk))) (h a (by simp))

theorem cm_letter_fee (v : OrbitLetters τ g x Z digits) {b L fee : ℕ}
    (hl : ∀ t z, (digits t z).length ≤ L)
    (h : ∀ t z, ∀ a ∈ digits t z, (v.error a).rank ≤ b ∧ v.cost a ≤ b)
    (hb : L*b ≤ fee)
    (hp : ∀ t z, digits t z = [] → Fintype.card ((v.H × v.A) × v.I) - Fintype.card X ≤ fee) :
    ∀ t z, ((digits t z).map fun l => (v.error l).rank).sum ≤ fee ∧
      (if (digits t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card X else 0) +
        ((digits t z).map v.cost).sum ≤ fee := by
  intro t z
  have bound := (Nat.mul_le_mul_right b (hl t z)).trans hb
  refine ⟨(letter_sum_bound _ b (digits t z) fun a ha => (h t z a ha).1).trans bound, ?_⟩
  have hc := (letter_sum_bound v.cost b (digits t z) fun a ha => (h t z a ha).2).trans bound
  cases he : digits t z with
  | nil => simpa using hp t z he
  | cons a l => simpa [he] using hc

private theorem wave_sum_bound {ι : Type} (S : Finset ι) (w : ι → ℂ) (q : ι → ℝ)
    {W B : ℝ} (h : ∀ j ∈ S, q j ≤ B) (hb : 0 ≤ B) (hw : ∑ j ∈ S, ‖w j‖ ≤ W) :
    (∑ j ∈ S, ‖w j‖ * q j) ≤ W * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw hb)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h j hj) (norm_nonneg _)

set_option maxHeartbeats 1500000 in
theorem cm_wave_bounds (v : OrbitLetters τ g x Z digits) {L : ℕ} {W δ coreBound : ℝ}
    (w : Fin (m*s) × Bool → ℕ → K) (u : Fin (m*s) × Bool → ℕ → ℤ)
    (hl : ∀ t z, (digits t z).length ≤ L)
    (hw : ∀ t, (∑ j ∈ waveIndices x, ‖orbitEmbedding τ g (w t j)‖) ≤ W)
    (hd : W * ((max 1 (Fintype.card X : ℝ))^L * ((L+1 : ℕ) : ℝ) * v.digitSize^L * v.digitError) ≤ δ)
    (hb : W * (max 1 |(Fintype.card v.H : ℝ) * v.matrixSize|)^L ≤ coreBound) :
    (∀ t, (∑ j ∈ waveIndices x, ‖orbitEmbedding τ g (w t j)‖ *
      ((Fintype.card X : ℝ)^(digits t (u t j)).length *
        ((digits t (u t j)).length + 1 : ℕ) * v.digitSize^(digits t (u t j)).length * v.digitError)) ≤ δ) ∧
    (∀ t, (∑ j ∈ waveIndices x, ‖orbitEmbedding τ g (w t j)‖ *
      ((Fintype.card v.H : ℝ) * v.matrixSize)^(digits t (u t j)).length) ≤ coreBound) := by
  have hsize := v.hDigit
  have herror := v.hError
  constructor
  · intro t
    refine le_trans (wave_sum_bound _ (fun j => orbitEmbedding τ g (w t j)) _ ?_ ?_ (hw t)) hd
    · intro j _
      have hj := hl t (u t j)
      have hpow : (Fintype.card X : ℝ)^(digits t (u t j)).length ≤ (max 1 (Fintype.card X : ℝ))^L :=
        (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
          (pow_le_pow_right₀ (le_max_left _ _) hj)
      have hn : (((digits t (u t j)).length + 1 : ℕ) : ℝ) ≤ ((L+1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hj 1
      have hp := pow_le_pow_right₀ hsize hj
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul hpow hn (by positivity) (by positivity)) hp
          (by positivity) (by positivity)) herror
    · positivity
  · intro t
    refine le_trans (wave_sum_bound _ (fun j => orbitEmbedding τ g (w t j)) _ ?_ ?_ (hw t)) hb
    · intro j _
      refine (le_abs_self _).trans ?_
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (hl t (u t j)))
    · positivity
end Q484.Signed
