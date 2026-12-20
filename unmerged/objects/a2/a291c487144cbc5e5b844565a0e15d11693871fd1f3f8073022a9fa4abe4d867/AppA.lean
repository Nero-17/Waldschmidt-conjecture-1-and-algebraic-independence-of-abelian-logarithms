import Q484.Stopping.ColumnBasis
import Q484.Stopping.Minor
import Q484.Tensor.SepTail

namespace Q484.Tensor

open Q484.Stopping

variable {κ : Type} [Fintype κ] {n : ℕ}

theorem sep_minor_form (a : Fin n → κ → ℤ) (X : κ → ℤ)
    (h : LinearIndependent ℂ (fun i => integralForm ℂ (Fin.cons (α := fun _ => κ → ℤ) X a i)))
    (B : ℕ) (ha : ∀ i j, (a i j).natAbs ≤ B) :
    ∃ F : (κ → ℤ) →ₗ[ℤ] ℤ, F X ≠ 0 ∧ (∀ i, F (a i) = 0) ∧
      ∀ Y, (∀ j, |Y j| ≤ 1) → |F Y| ≤ ((n+1)*n.factorial*B^n : ℕ) := by
  obtain ⟨e,he⟩ := integralForm_column_basis (Fin.cons (α := fun _ => κ → ℤ) X a) h
  let M := fun Y : κ → ℤ => Matrix.of fun i j : Fin (n+1) => Fin.cons (α := fun _ => κ → ℤ) Y a i (e j)
  let c := fun j : Fin (n+1) => (-1 : ℤ)^j.val *
    (Matrix.of fun i k : Fin n => a i (e (j.succAbove k))).det
  let F : (κ → ℤ) →ₗ[ℤ] ℤ := {
    toFun := fun Y => ∑ j, c j * Y (e j)
    map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.mul_sum, mul_left_comm] }
  have eq (Y) : F Y = (M Y).det := by
    change (∑ j, c j * Y (e j)) = _
    rw [Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    unfold c
    rw [mul_right_comm]
    rfl
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [eq]
    intro hz
    apply he
    change ((Int.castRingHom ℂ).mapMatrix (M X)).det = 0
    rw [← RingHom.map_det,hz,map_zero]
  · intro i
    rw [eq]
    apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i)
    ext j
    simp [M]
  · intro Y hY
    change |∑ j, c j * Y (e j)| ≤ _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin (n+1), ((n.factorial * B^n : ℕ) : ℤ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        apply (mul_le_of_le_one_right (abs_nonneg _) (hY _)).trans
        simp only [c,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        rw [← Int.natCast_natAbs]
        exact_mod_cast stopping_minor_size _ B (fun i k => ha i (e (j.succAbove k)))
      _ = _ := by simp [mul_assoc]


/-- Membership in a rational span, clearing one common denominator. -/
def sepInSpan (a : Fin n → κ → ℤ) (x : κ → ℤ) : Prop :=
  ∃ d : ℤ, d ≠ 0 ∧ d • x ∈ Submodule.span ℤ (Set.range a)

theorem sepTailOfMinor (a : Fin n → κ → ℤ) (X : Fin 5 → κ → ℤ)
    (h : ∃ t, LinearIndependent ℂ (fun i =>
      integralForm ℂ (Fin.cons (α := fun _ => κ → ℤ) (X t) a i)))
    (B : ℕ) (ha : ∀ i j, (a i j).natAbs ≤ B)
    (hx : ∀ i j, |X i j| ≤ 1)
    (z H R : ℤ) (hz : z ≠ 0) (hz1 : z ≠ 1)
    (hR : (((n+1)*n.factorial*B^n : ℕ) : ℤ) ≤ R) (hH : R < |H|)
    (hl : sepInSpan a ((z*(z-1)) • X 0 + ((1-z)*(H+1+z)) • X 1))
    (hc : sepInSpan a ((z*(z-1)) • (H • X 2 + X 3) + ((1-z)*(H+1+z)) • X 4)) :
    ∃ b : ℕ, (b : ℤ) ∣ H+1 ∧ ∃ v : ℤ, z = (b : ℤ)*v ∧ |v| ≤ R := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨F,hF,hzero,hsize⟩ := sep_minor_form a (X t) ht B ha
  have van (Y) (hy : sepInSpan a Y) : F Y = 0 := by
    obtain ⟨d,hd,hdY⟩ := hy
    have hs : Submodule.span ℤ (Set.range a) ≤ LinearMap.ker F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hzero i
    have he : F (d • Y) = 0 := hs hdY
    rw [map_smul,smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hd
  have he := van _ hl
  have hf := van _ hc
  simp only [map_add,map_smul,smul_eq_mul] at he hf
  refine sepTailBound (u₁ := F (X 0)) (u₃ := F (X 2)) hz
    ((hsize _ (hx 1)).trans hR) ((hsize _ (hx 4)).trans hR)
    ((hsize _ (hx 3)).trans_lt (hR.trans_lt hH)) ?_ ?_ ?_
  · rintro ⟨h₀,h₁,h₂,h₃,h₄⟩
    apply hF
    fin_cases t <;> assumption
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hz1)
    linear_combination he
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hz1)
    linear_combination hf

end Q484.Tensor
