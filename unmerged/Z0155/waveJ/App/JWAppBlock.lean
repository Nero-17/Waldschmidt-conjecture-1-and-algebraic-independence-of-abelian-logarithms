import JTAppBlock
import JUAppPoly

namespace Q484.Tensor
open Q484.Stopping
open scoped Classical

/-- The same numbering indexes the separated nodes and all cardinal polynomials. -/
theorem jwAppBlock {N m : ℕ} [NeZero N] [NeZero m]
    (hm : m ∣ N) (H : ℤ) (τ b : ℂ) (hb : b.im ≠ 0)
    (s : Finset (Multiplicative ((Fin 3 × Fin 3) → ZMod N)))
    (block : ∀ i ∈ s, ∀ j ∈ s, latticePair (rectSubgroup hm H) i =
      latticePair (rectSubgroup hm H) j) :
    ∃ e : Fin s.card ≃ ↥s,
    let f := latticeNode (fun t : Fin 3 × Fin 3 => sepZ τ b t.1 t.2)
    let z := fun i => f (e i).val
    (∀ i j, i ≠ j →
      ((N / m : ℕ) : ℝ) * ‖b‖ * min 1 |b.im| ≤ ‖z i - z j‖) ∧
    ∃ p : Fin s.card → Polynomial ℂ, ∀ i,
      (p i).natDegree < s.card ∧
      (∀ j, (p i).eval (z j) = if j = i then 1 else 0) ∧
      (∀ j, (p i).eval (z j) =
        (∏ k ∈ s.erase (e i).val, (z j - f k)) /
        (∏ k ∈ s.erase (e i).val, (z i - f k))) ∧
      (∀ w : ℂ, ∀ R : ℝ, (∀ j, ‖w - z j‖ ≤ R) →
        ‖∏ k ∈ Finset.univ.erase i, (w - z k) / (z i - z k)‖ ≤
        (R / (((N / m : ℕ) : ℝ) * ‖b‖ * min 1 |b.im|)) ^ (s.card - 1)) := by
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  refine ⟨e, ?_⟩
  intro f z
  have hinj : Function.Injective (fun i => (e i).val) :=
    fun _ _ h => e.injective (Subtype.ext h)
  have hsep : ∀ i j, i ≠ j →
      ((N / m : ℕ) : ℝ) * ‖b‖ * min 1 |b.im| ≤ ‖z i - z j‖ := by
    intro i j hij
    exact rect_sep hm H τ b (e i).val (e j).val
      (block _ (e i).property _ (e j).property) (fun h => hij (hinj h.symm))
  have hq : 0 < N / m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hm) (NeZero.pos m)
  have hn : b ≠ 0 := fun h => hb (by simp [h])
  have hp : 0 < ((N / m : ℕ) : ℝ) * ‖b‖ * min 1 |b.im| :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hq) (norm_pos_iff.mpr hn))
      (lt_min zero_lt_one (abs_pos.mpr hb))
  refine ⟨hsep, fun i => juAppPolynomial Finset.univ z
    (fun j => if j = i then 1 else 0), ?_⟩
  intro i
  have heval (j : Fin s.card) :
      (juAppPolynomial Finset.univ z (fun k => if k = i then 1 else 0)).eval (z j) =
        if j = i then 1 else 0 :=
    juAppPolynomial_eval (s := Finset.univ) (z := z) hp (fun k _ l _ => hsep k l)
      (fun k => if k = i then 1 else 0) (Finset.mem_univ j)
  refine ⟨?_, heval, ?_, ?_⟩
  · have hd := juAppPolynomial_degree Finset.univ z (fun j => if j = i then 1 else 0)
    rw [Finset.card_univ, Fintype.card_fin] at hd
    exact hd.trans_lt (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt) Nat.one_pos)
  · intro j
    rw [heval, rect_block_cardinal25 hm H τ b hb s block (e i).property (e j).property]
    by_cases h : j = i
    · subst j
      simp
    · exact (if_neg h).trans (if_neg (show (e j).val ≠ (e i).val from
        fun he => h (hinj he))).symm
  · intro w R hw
    simpa only [Finset.card_univ, Fintype.card_fin] using
      lagrange_basis_norm_le (s := Finset.univ) (z := z) (w := w) (R := R)
        hp (fun k _ l _ => hsep k l)
        (fun k _ => hw k) (Finset.mem_univ i)

end Q484.Tensor
