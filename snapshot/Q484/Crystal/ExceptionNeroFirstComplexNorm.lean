import Q484.Crystal.ExceptionNeroFirstComplexRead
namespace Q484.Crystal.NeroFirstCopy
open Q484.Tensor Finset
open scoped Classical

theorem firstComplexHalf {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}
    (p : Fin k → I) (u : Fin k → Fin 2)
    (bal : ∀ i, ((univ.filter fun t => p t = i).filter fun t => u t = 0).card =
      ((univ.filter fun t => p t = i).filter fun t => u t = 1).card) :
    (univ.filter fun t => u t = 0).card = k/2 ∧
      (univ.filter fun t => u t = 1).card = k/2 := by
  have aux (a : Fin 2) :
      (∑ i, ((univ.filter fun t => p t = i).filter fun t => u t = a).card) =
        (univ.filter fun t => u t = a).card := by
    have cnt (s : Finset (Fin k)) : (s.filter fun t => u t = a).card =
        ∑ t ∈ s, if u t = a then (1 : ℕ) else 0 := by
      rw [← sum_filter]
      simp
    simp only [cnt, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  have eq := (aux 0).symm.trans ((sum_congr rfl fun i _ => bal i).trans (aux 1))
  have split := Finset.card_filter_add_card_filter_not (s := univ) (fun j => u j = 0)
  have neg : (fun j => u j ≠ 0) = (fun j => u j = 1) := by
    funext j
    apply propext
    generalize u j = t
    fin_cases t <;> decide
  simp only [neg,eq,card_univ,Fintype.card_fin] at split
  omega

theorem firstComplexNorm {I J L : Type} [Fintype I] [DecidableEq I] [Field L]
    {k : ℕ} (w : J → Fin k → I × Fin 4) (first : Fin k)
    (P : Matrix (Fin 2) (Fin 2) L) (hp : P.det ≠ 0)
    (Ψ : J → (Fin k → Fin 2) → L) (q : J → (Fin k → Fin 2) → ℚ) [CharZero L]
    (hq : ∀ j r, (q j r : L) = ∑ u, P.det^(k/2) * Ψ j u * tensorMatrix k P⁻¹ u r)
    (bal : ∀ j u, Ψ j u ≠ 0 → ∀ i,
      ((univ.filter fun t => (w j t).1 = i).filter fun t => u t = 0).card =
      ((univ.filter fun t => (w j t).1 = i).filter fun t => u t = 1).card)
    (σ : L →+* ℂ) (v : Fin 2 → ℂ) :
    ∀ j b, (∑ a, (q j a : ℂ) * wordTensor w first
      (fun _ => P.map σ * Matrix.diagonal v) j a b) =
      (σ P.det * (v 0 * v 1))^(k/2) * σ (Ψ j b) := by
  intro j b
  let U := P.map σ * Matrix.diagonal v
  have hh (a) : (q j a : ℂ) = ∑ u, σ P.det^(k/2) * σ (Ψ j u) *
      tensorMatrix k ((P⁻¹).map σ) u a := by
    rw [← map_ratCast σ, hq]
    simp only [map_sum,map_mul,map_pow,tensorMatrix,Matrix.of_apply,map_prod,Matrix.map_apply]
  have eq : (P⁻¹).map σ * U = Matrix.diagonal v := by
    have inv : (P⁻¹).map σ * P.map σ = 1 := by
      rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp)]
      ext a b
      simp [Matrix.one_apply]
    unfold U
    rw [← Matrix.mul_assoc, inv, Matrix.one_mul]
  change (∑ a, (q j a : ℂ) * tensorMatrix k U a b) = _
  simp_rw [hh, Finset.sum_mul]
  rw [sum_comm]
  have step (u) : (∑ a, σ P.det^(k/2) * σ (Ψ j u) *
      tensorMatrix k ((P⁻¹).map σ) u a * tensorMatrix k U a b) =
      σ P.det^(k/2) * σ (Ψ j u) * tensorMatrix k (Matrix.diagonal v) u b := by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [← eq, tensorMatrix_mul k ((P⁻¹).map σ) U, Matrix.mul_apply]
  simp_rw [step]
  rw [sum_eq_single b]
  · by_cases hz : Ψ j b = 0
    · simp [hz]
    have hc := firstComplexHalf (fun t => (w j t).1) b (bal j b hz)
    have diag : tensorMatrix k (Matrix.diagonal v) b b = (v 0 * v 1)^(k/2) := by
      simp only [tensorMatrix, Matrix.of_apply, Matrix.diagonal_apply_eq]
      have hv (t) : v (b t) = (if b t = 0 then v 0 else 1) * (if b t = 1 then v 1 else 1) := by
        generalize b t = z
        fin_cases z <;> simp
      simp only [hv, prod_mul_distrib, ← prod_filter, prod_const, hc.1,hc.2,mul_pow]
    rw [diag,mul_pow (σ P.det)]
    ring
  · intro u _ hu
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    unfold tensorMatrix
    have hz : Matrix.diagonal v (u i) (b i) = 0 := by simp [Matrix.diagonal_apply,hi]
    rw [Matrix.of_apply,prod_eq_zero (f := fun t => Matrix.diagonal v (u t) (b t))
      (mem_univ i) hz,mul_zero]
  · simp

end Q484.Crystal.NeroFirstCopy
