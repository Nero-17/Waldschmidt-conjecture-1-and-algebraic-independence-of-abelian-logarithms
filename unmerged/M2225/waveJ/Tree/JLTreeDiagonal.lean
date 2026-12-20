import JKTreeBasis

noncomputable section

namespace Q484.Compression.JKTreeBasis

variable {C H E : Type*} [Fintype C] [DecidableEq C] [Fintype H] [DecidableEq H]

def weight (a : C → ℤ) (y : H → ℤ) (j : ℕ) (i : C × H) : ℤ :=
  -2 * a i.1 * y i.2 + (j : ℤ) * (a i.1)^2

def gauge (X : ℂ) (w : C × H → ℤ) : Matrix (C × H) (C × H) ℂ :=
  Matrix.diagonal (fun i => X ^ (w i))

theorem gauge_cancel {X : ℂ} (hx : X ≠ 0) (w : C × H → ℤ) :
    gauge X w * gauge X (-w) = 1 := by
  ext i k
  by_cases h : i = k
  · subst k
    simp only [gauge, Matrix.diagonal_mul, Matrix.diagonal_apply_eq,
      Pi.neg_apply, ← zpow_add₀ hx, add_neg_cancel, zpow_zero, Matrix.one_apply_eq]
  · simp [gauge, Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.one_apply, h]

def commonBlock (C : Type*) [DecidableEq C] (X : ℂ) (y : H → ℤ)
    (L : Matrix H H ℂ) : Matrix (C × H) (C × H) ℂ :=
  Matrix.of fun i k => if i.1 = k.1 then X ^ ((y i.2 - y k.2)^2) * L i.2 k.2 else 0

def paddedBlock (X : ℂ) (a : C → ℤ) (y : H → ℤ)
    (L : Matrix H H ℂ) : Matrix (C × H) (C × H) ℂ :=
  Matrix.of fun i k => if i.1 = k.1 then
    X ^ ((y i.2 - y k.2 - a i.1)^2) * L i.2 k.2 else 0

theorem padded_gauge {X : ℂ} (hx : X ≠ 0) (a : C → ℤ) (y : H → ℤ)
    (j : ℕ) (L : Matrix H H ℂ) :
    paddedBlock X a y L = gauge X (weight a y (j+1)) * commonBlock C X y L *
      gauge X (-weight a y j) := by
  ext i k
  simp only [paddedBlock, commonBlock, gauge, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.of_apply, Pi.neg_apply]
  by_cases h : i.1 = k.1
  · rw [if_pos h, if_pos h]
    have hw : (y i.2 - y k.2 - a i.1)^2 =
        weight a y (j+1) i + (y i.2 - y k.2)^2 + -weight a y j k := by
      unfold weight
      rw [h, Nat.cast_add, Nat.cast_one]
      ring
    rw [hw, zpow_add₀ hx, zpow_add₀ hx]
    ring
  · simp [h]

theorem diagonal_chain {X : ℂ} (hx : X ≠ 0) (a : C → ℤ) (y : H → ℤ)
    (L : ℕ → Matrix H H ℂ) (corr : ℕ → Matrix (C × H) (C × H) ℂ)
    (out : Matrix E (C × H) ℂ) (input : Matrix (C × H) E ℂ) (n : ℕ) :
    out * run (fun j => paddedBlock X a y (L j) + corr j) input n =
      (out * gauge X (weight a y n)) *
        run (fun j => commonBlock C X y (L j) +
          gauge X (-weight a y (j+1)) * corr j * gauge X (weight a y j))
          (gauge X (-weight a y 0) * input) n ∧
    ∀ j, (gauge X (-weight a y (j+1)) * corr j * gauge X (weight a y j)).rank =
      (corr j).rank := by
  let D := fun j => gauge X (weight a y j)
  let B := fun j => gauge X (-weight a y j)
  have inv : ∀ j, D j * B j = 1 := fun j => gauge_cancel hx _
  have rev : ∀ j, B j * D j = 1 := by
    intro j
    simpa only [neg_neg] using gauge_cancel hx (-weight a y j)
  constructor
  · have eq : (fun j => paddedBlock X a y (L j) + corr j) =
        (fun j => D (j+1) * commonBlock C X y (L j) * B j + corr j) := by
      funext j
      rw [padded_gauge hx a y j]
    rw [eq]
    exact basis_chain D B (fun j => commonBlock C X y (L j)) corr inv rev out input n
  · intro j
    exact correction_rank D B inv (corr j) j

end Q484.Compression.JKTreeBasis
