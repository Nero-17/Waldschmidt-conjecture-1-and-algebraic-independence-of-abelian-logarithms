import N50_Sweep
import Q484.Spectral.LatticeVertex
import Q484.Spectral.GramNorm
namespace Q484.Spectral
open scoped Matrix Classical
attribute [local instance] FixedPorts.positive
set_option maxHeartbeats 3200000
variable {α ι : Type} {d : α → Type} [Fintype α] [DecidableEq α]
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] [Fintype ι]

noncomputable def n50GramMean (V : Matrix ι (∀ i, d i) ℂ) :=
  ((Fintype.card (∀ i, d i → Bool) : ℂ) *
    (Fintype.card (∀ i, Equiv.Perm (d i)) : ℂ))⁻¹ •
      (∑ π : ∀ i, Equiv.Perm (d i), ∑ σ : ∀ i, d i → Bool,
        (legSignedColumns (V.submatrix id (legPerm π)) σ)ᴴ *
          legSignedColumns (V.submatrix id (legPerm π)) σ)

theorem n50_gram [Nonempty (∀ i, d i)] (V : Matrix ι (∀ i, d i) ℂ) :
    n50GramMean V = ((frobeniusSq V : ℂ) / (Fintype.card (∀ i, d i) : ℂ)) •
      (1 : Matrix (∀ i, d i) (∀ i, d i) ℂ) := by
  have h := legGramMatrixSum V
  rw [traceGramFrobenius] at h
  have hd : (Fintype.card (∀ i, d i) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hs : (Fintype.card (∀ i, d i → Bool) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hp : (Fintype.card (∀ i, Equiv.Perm (d i)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold n50GramMean
  rw [← inv_smul_smul₀ hd (∑ π : ∀ i, Equiv.Perm (d i), ∑ σ : ∀ i, d i → Bool,
        (legSignedColumns (V.submatrix id (legPerm π)) σ)ᴴ *
          legSignedColumns (V.submatrix id (legPerm π)) σ), h, smul_smul, smul_smul]
  congr 1
  field_simp

theorem n50_gram_ideal {r R n : ℕ} {A : Type} [Fintype A] {P : A → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P) (i : Fin n) :
    n50GramMean (latticeVertex c seq (latticeCellMatrix c) i) = 1 := by
  rw [n50_gram, (latticeVertex_signed c seq i).energy, Complex.ofReal_natCast,
    div_self (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), one_smul]
#print axioms n50_gram
#print axioms n50_gram_ideal
end Q484.Spectral
