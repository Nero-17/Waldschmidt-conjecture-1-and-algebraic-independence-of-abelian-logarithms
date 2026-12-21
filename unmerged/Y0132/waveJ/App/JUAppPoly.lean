import JTAppInterp
import Q484.Unnumbered.RectSep

namespace Q484
open Polynomial
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {z : ι → ℂ} {δ : ℝ}

noncomputable def juAppPolynomial (s : Finset ι) (z f : ι → ℂ) :
    Polynomial ℂ :=
  ∑ i ∈ s, C (f i) *
    ∏ k ∈ s.erase i, (X - C (z k)) * C ((z i - z k)⁻¹)

theorem juAppPolynomial_eval (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖z i - z j‖)
    (f : ι → ℂ) {j : ι} (hj : j ∈ s) :
    (juAppPolynomial s z f).eval (z j) = f j := by
  change evalRingHom (z j) (juAppPolynomial s z f) = f j
  unfold juAppPolynomial
  simp only [map_sum, map_mul, map_prod, map_sub]
  have hC (a : ℂ) : evalRingHom (z j) (C a) = a := eval_C
  have hX : evalRingHom (z j) X = z j := eval_X
  simpa only [hC, hX, div_eq_mul_inv] using
    jtAppInterp hδ hsep f hj

theorem juAppPolynomial_degree (s : Finset ι) (z f : ι → ℂ) :
    (juAppPolynomial s z f).natDegree ≤ s.card - 1 := by
  have hprod (i : ι) (t : Finset ι) :
      (∏ k ∈ t, (X - C (z k)) * C ((z i - z k)⁻¹)).natDegree ≤ t.card := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert k t hk ih =>
      rw [Finset.prod_insert hk, Finset.card_insert_of_notMem hk, Nat.add_comm]
      refine natDegree_mul_le.trans (Nat.add_le_add ?_ ih)
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C, add_zero]
      exact (natDegree_sub_le _ _).trans (by simp)
  have hsum (t : Finset ι) (ht : t ⊆ s) :
      (∑ i ∈ t, C (f i) *
        ∏ k ∈ s.erase i, (X - C (z k)) * C ((z i - z k)⁻¹)).natDegree ≤
          s.card - 1 := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi]
      refine (natDegree_add_le _ _).trans (max_le ?_ (ih (fun a ha =>
        ht (Finset.mem_insert_of_mem ha))))
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C, zero_add, ← Finset.card_erase_of_mem (ht (Finset.mem_insert_self i t))]
      exact hprod i _
  exact hsum s (by exact fun _ h => h)

theorem juAppPolynomial_cutoff (s : Finset ι) (z f : ι → ℂ)
    {n : ℕ} (hn : s.card ≤ n) : (juAppPolynomial s z f).coeff n = 0 := by
  by_cases hs : s = ∅
  · simp [hs, juAppPolynomial]
  have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  exact coeff_eq_zero_of_natDegree_lt ((juAppPolynomial_degree s z f).trans_lt (by omega))

namespace Tensor
open Q484.Stopping
open scoped Classical

theorem juAppRectPolynomial {N m : ℕ} [NeZero N] [NeZero m]
    (hm : m ∣ N) (H : ℤ) (τ b : ℂ) (hb : b.im ≠ 0)
    (s : Finset (Multiplicative ((Fin 3 × Fin 3) → ZMod N)))
    (block : ∀ i ∈ s, ∀ j ∈ s, latticePair (rectSubgroup hm H) i =
      latticePair (rectSubgroup hm H) j)
    (f : Multiplicative ((Fin 3 × Fin 3) → ZMod N) → ℂ) :
    ∃ p : Polynomial ℂ, (∀ j ∈ s, p.eval
      (latticeNode (fun a : Fin 3 × Fin 3 => sepZ τ b a.1 a.2) j) = f j) ∧
      ∀ n ≥ s.card, p.coeff n = 0 := by
  have hq : 0 < N / m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hm) (NeZero.pos m)
  have hn : b ≠ 0 := by
    intro h
    exact hb (by simp [h])
  have hp : 0 < ((N / m : ℕ) : ℝ) * ‖b‖ * min 1 |b.im| :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hq) (norm_pos_iff.mpr hn))
      (lt_min zero_lt_one (abs_pos.mpr hb))
  refine ⟨juAppPolynomial s (latticeNode (fun a : Fin 3 × Fin 3 =>
    sepZ τ b a.1 a.2)) f, ?_, fun _ h => juAppPolynomial_cutoff _ _ _ h⟩
  intro j hj
  exact juAppPolynomial_eval hp
    (fun i hi k hk hik => rect_sep hm H τ b i k (block i hi k hk) (Ne.symm hik)) f hj

end Tensor
end Q484
