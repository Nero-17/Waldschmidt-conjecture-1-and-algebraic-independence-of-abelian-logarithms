import Mathlib
namespace Q484.TraceFull
open scoped Classical
noncomputable section
variable {X U F A : Type} [Fintype X] [DecidableEq X] [Field F]

def word1450Factor (letters : U → Matrix X X F) :
    (w : List U) → X → X → (Fin w.length → X) → Fin (w.length + 1) → F
  | [], i, j, _ => fun _ => (1 : Matrix X X F) i j
  | u :: w, i, j, p => Fin.cons (letters u i (p 0))
      (word1450Factor letters w (p 0) j (fun k => p k.succ))

theorem word1450_sum (letters : U → Matrix X X F) (w : List U) (i j : X) :
    (w.map letters).prod i j =
      ∑ p : Fin w.length → X, ∏ k, word1450Factor letters w i j p k := by
  induction w generalizing i with
  | nil => simp [word1450Factor]
  | cons u w ih =>
    let e := Fin.consEquiv (fun _ : Fin (w.length + 1) => X)
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    change _ = ∑ p : Fin (w.length + 1) → X,
      ∏ k, word1450Factor letters (u :: w) i j p k
    rw [← e.sum_comp (fun p => ∏ k, word1450Factor letters (u :: w) i j p k),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ih y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    change _ = ∏ k : Fin (w.length + 1 + 1),
      word1450Factor letters (u :: w) i j (Fin.cons y p) k
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [word1450Factor, Fin.cons_zero, Fin.cons_succ]

theorem word1450_factor_mem (P : F → Prop) (letters : U → Matrix X X F)
    (h : ∀ u i j, P (letters u i j)) (h0 : P 0) (h1 : P 1)
    (w : List U) (i j : X) (p : Fin w.length → X) (k : Fin (w.length + 1)) :
    P (word1450Factor letters w i j p k) := by
  induction w generalizing i with
  | nil =>
    rw [word1450Factor, Matrix.one_apply]
    split
    · exact h1
    · exact h0
  | cons u w ih =>
    rw [word1450Factor]
    refine Fin.cases ?_ (fun k => ?_) k
    · simpa only [Fin.cons_zero] using h u i (p 0)
    · simpa only [Fin.cons_succ] using ih (p 0) (fun k => p k.succ) k

abbrev Word1450Path (X : Type) (s : Finset A) (digits : A → List U) :=
  Option (Σ a : ↥s, Fin (digits a.val).length → X)

def word1450Length (s : Finset A) (digits : A → List U) :
    Word1450Path X s digits → ℕ
  | none => 1
  | some q => (digits q.1.val).length + 2

def word1450Sample (letters : U → Matrix X X F) (s : Finset A)
    (coeff : A → F) (digits : A → List U) (corr : Matrix X X F)
    (i j : X) : (p : Word1450Path X s digits) → Fin (word1450Length s digits p) → F
  | none => fun _ => corr i j
  | some q => Fin.cons (coeff q.1.val)
      (word1450Factor letters (digits q.1.val) i j q.2)

theorem word1450_sample_sum (letters : U → Matrix X X F) (s : Finset A)
    (coeff : A → F) (digits : A → List U) (corr : Matrix X X F) (i j : X) :
    ((∑ a ∈ s, coeff a • ((digits a).map letters).prod) + corr) i j =
      ∑ p : Word1450Path X s digits, ∏ k, word1450Sample letters s coeff digits corr i j p k := by
  rw [Matrix.add_apply, Matrix.sum_apply, Fintype.sum_option]
  have he : (∑ a ∈ s, (coeff a • ((digits a).map letters).prod) i j) =
      ∑ q : (Σ a : ↥s, Fin (digits a.val).length → X),
        ∏ k, word1450Sample letters s coeff digits corr i j (some q) k := by
    rw [Fintype.sum_sigma, ← Finset.sum_attach s
      (fun a => (coeff a • ((digits a).map letters).prod) i j)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, word1450_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    change _ = ∏ k : Fin ((digits a.val).length + 1 + 1),
      Fin.cons (coeff a.val) (word1450Factor letters (digits a.val) i j p) k
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  have hn : (∏ k, word1450Sample letters s coeff digits corr i j none k) = corr i j := by
    change (∏ _k : Fin 1, corr i j) = corr i j
    simp
  rw [he, hn, add_comm]
end
end Q484.TraceFull
