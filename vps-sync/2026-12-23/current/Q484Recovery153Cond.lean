import Mathlib
namespace Q484.Curve.Recovery153
variable {G : Type*} [AddCommGroup G]

def traceFive (G : Type*) [AddCommGroup G] : (Fin 5 → G) →+ G where
  toFun x := ∑ i, x i
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

def diagonal (f : G →+ G) : (traceFive G).ker →+ (traceFive G).ker where
  toFun x := ⟨fun i => f (x.val i), by
    change ∑ i, f (x.val i) = 0
    rw [← map_sum, show ∑ i, x.val i = 0 from x.property, map_zero]⟩
  map_zero' := by
    apply Subtype.ext
    funext i
    exact map_zero f
  map_add' x y := by
    apply Subtype.ext
    funext i
    exact map_add f (x.val i) (y.val i)

/-- Conditional on the geometric CM and independent conjugation actions on E,
and on the chosen rational nontorsion point in the five-coordinate model. -/
theorem noFixedMultiple (cm conj : G →+ G)
    (square : ∀ x, cm (cm x) = -x)
    (anti : ∀ x, conj (cm x) = -cm (conj x))
    (T : (traceFive G).ker) (fixed : diagonal conj T = T)
    (order : ∀ n : ℕ, 0 < n → n • T ≠ 0) (n : ℕ) (hn : 0 < n) :
    diagonal conj (n • diagonal cm T) ≠ n • diagonal cm T := by
  have hc : diagonal conj (diagonal cm T) = -diagonal cm (diagonal conj T) := by
    apply Subtype.ext
    funext i
    exact anti (T.val i)
  have hs : diagonal cm (diagonal cm T) = -T := by
    apply Subtype.ext
    funext i
    exact square (T.val i)
  intro he
  rw [map_nsmul, hc, fixed, smul_neg] at he
  have hz : (2 * n) • diagonal cm T = 0 := by
    rw [mul_smul, two_smul]
    exact (congrArg (fun u => u + n • diagonal cm T) he).symm.trans (neg_add_cancel _)
  have h := congrArg (diagonal cm) hz
  rw [map_nsmul, hs, smul_neg, map_zero, neg_eq_zero] at h
  exact order (2*n) (by omega) h

/-- Backfill the rational-point inclusion in the trace model and its Galois
invariance. The same rational point is used for every positive multiple. -/
theorem outsideRationalHull {A : Type*} [AddCommGroup A]
    (inc : A →+ (traceFive G).ker) (hinj : Function.Injective inc)
    (cm conj : G →+ G) (square : ∀ x, cm (cm x) = -x)
    (anti : ∀ x, conj (cm x) = -cm (conj x))
    (rational : ∀ x, diagonal conj (inc x) = inc x)
    (T : A) (order : ∀ n : ℕ, 0 < n → n • T ≠ 0) :
    ¬ ∃ n : ℕ, 0 < n ∧ n • diagonal cm (inc T) ∈ inc.range := by
  rintro ⟨n, hn, x, hx⟩
  apply noFixedMultiple cm conj square anti (inc T) (rational T) _ n hn
  · rw [← hx, rational]
  · intro m hm h
    apply order m hm
    apply hinj
    rw [map_nsmul, map_zero, h]
end Q484.Curve.Recovery153
