import Mathlib

namespace Q484.Crystal
open MvPolynomial
noncomputable section

variable {σ K ι : Type*} [Field K]

private def fourZero [DecidableEq σ] (i : σ) :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval (fun j => if j = i then 0 else X j)

private theorem fourZero_dvd [DecidableEq σ] (i : σ) (P : MvPolynomial σ K) :
    X i ∣ P - fourZero i P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [fourZero]
  | add P Q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X P j hp =>
    rw [map_mul]
    by_cases h : j = i
    · subst j
      have hh : fourZero i (X i : MvPolynomial σ K) = 0 := by simp [fourZero]
      rw [hh, mul_zero, sub_zero]
      exact dvd_mul_left _ _
    · have hh : fourZero i (X j : MvPolynomial σ K) = X j := by simp [fourZero,h]
      rw [hh, ← sub_mul]
      exact dvd_mul_of_dvd_left hp _

theorem fourLeak_clear [DecidableEq σ] (i : σ) (D P : MvPolynomial σ K)
    (hn : fourZero i D ≠ 0) (h : ℕ) (hd : D ∣ X i ^ h * P) : D ∣ P := by
  induction h with
  | zero => simpa using hd
  | succ h ih =>
    apply ih
    rw [pow_succ',mul_assoc] at hd
    obtain ⟨Q,hQ⟩ := hd
    have e := congrArg (fourZero (K:=K) i) hQ
    have hx : fourZero i (X i : MvPolynomial σ K) = 0 := by simp [fourZero]
    rw [map_mul,map_mul,hx,zero_mul] at e
    have z := (mul_eq_zero.mp e.symm).resolve_left hn
    obtain ⟨R,hR⟩ := fourZero_dvd i Q
    rw [z,sub_zero] at hR
    refine ⟨R,mul_left_cancel₀ (X_ne_zero i) ?_⟩
    rw [hQ,hR]
    ring

def fourLeakForm (a b x y : ι → σ) (i : ι) : MvPolynomial σ K :=
  X (a i) * X (x i) + X (b i) * X (y i)

private theorem fourLeak_at_zero [DecidableEq σ] (a b x y : ι → σ)
    (ha : ∀ i j, a j ≠ x i) (hb : ∀ i j, b j ≠ x i) (hy : ∀ i j, y j ≠ x i)
    (i j : ι) : fourZero (x i) (fourLeakForm (K:=K) a b x y j) ≠ 0 := by
  have aux (r : ι) (hr : x j = x r) :
      fourZero (x r) (fourLeakForm (K:=K) a b x y j) ≠ 0 := by
    simp only [fourZero, fourLeakForm, map_add, map_mul, aeval_X, if_neg (ha r j),
      if_neg (hb r j), if_neg (hy r j), if_pos hr, mul_zero, zero_add]
    exact mul_ne_zero (X_ne_zero _) (X_ne_zero _)
  by_cases h : x j = x i
  · exact aux i h
  have he : fourZero (x i) (fourLeakForm (K:=K) a b x y j) =
      fourLeakForm (K:=K) a b x y j := by
    simp only [fourZero,fourLeakForm,map_add,map_mul,aeval_X,if_neg (ha i j),
      if_neg (hb i j),if_neg (hy i j),if_neg h]
  rw [he]
  intro hz
  apply aux j rfl
  rw [hz,map_zero]

theorem fourLeak_global (s : Finset ι) (a b x y : ι → σ)
    (ha : ∀ i j, a j ≠ x i) (hb : ∀ i j, b j ≠ x i) (hy : ∀ i j, y j ≠ x i)
    (r h : ι → ℕ) (P : MvPolynomial σ K)
    (hd : (∏ i ∈ s, fourLeakForm a b x y i ^ r i) ∣ (∏ i ∈ s, X (x i) ^ h i) * P) :
    (∏ i ∈ s, fourLeakForm a b x y i ^ r i) ∣ P := by
  classical
  let D : MvPolynomial σ K := ∏ i ∈ s, fourLeakForm a b x y i ^ r i
  have hn (i : ι) : fourZero (x i) D ≠ 0 := by
    unfold D
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => by
      rw [map_pow]
      exact pow_ne_zero _ (fourLeak_at_zero a b x y ha hb hy i j)
  suffices ∀ u : Finset ι, D ∣ (∏ i ∈ u, X (x i) ^ h i) * P → D ∣ P from this s hd
  intro u
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    intro hD
    rw [Finset.prod_insert hi,mul_assoc] at hD
    exact ih (fourLeak_clear _ D _ (hn i) (h i) hD)

#print axioms fourLeak_global
end
end Q484.Crystal
