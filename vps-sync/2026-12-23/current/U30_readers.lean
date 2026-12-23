import Mathlib
namespace Q484.Perimeter.U30

theorem local_integer_tests (g i u v : ℤ) :
    g - i - v + u = g + (u - i) + (-v) ∧
    g^2 - i^2 - 2*i*v + 2*i*u = g^2 + (2*i*u - i^2) + (-2*i*v) := by
  constructor <;> ring

theorem readers {m : ℕ} (g i u v : Fin m → ℤ) :
    ((∀ j, g j - i j - v j + u j = 0) ∧
      (∑ j, (g j ^ 2 - i j ^ 2 - 2 * i j * v j + 2 * i j * u j)) = 0) ↔
    (g = i ∧ u = v) := by
  constructor
  · rintro ⟨h, hs⟩
    have hz : (∑ j, (g j - i j)^2) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl ?_) hs
      intro j _
      linear_combination -2 * i j * h j
    have he : g = i := by
      funext j
      have hle := Finset.single_le_sum (f := fun k => (g k - i k)^2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      rw [hz] at hle
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    refine ⟨he, ?_⟩
    funext j
    have hj := h j
    rw [he] at hj
    omega
  · rintro ⟨rfl, rfl⟩
    constructor
    · intro j
      ring
    · apply Finset.sum_eq_zero
      intro j _
      ring

theorem free_wire {m q : ℕ} (i u : Fin m → Fin q) :
    ∃! p : (Fin m → Fin q) × (Fin m → Fin q),
      ((∀ j, ((p.1 j).val : ℤ) - (i j).val - (p.2 j).val + (u j).val = 0) ∧
       (∑ j, (((p.1 j).val : ℤ)^2 - ((i j).val : ℤ)^2 -
         2 * ((i j).val : ℤ) * (p.2 j).val + 2 * ((i j).val : ℤ) * (u j).val)) = 0) := by
  let lift := fun w : Fin m → Fin q => fun j => ((w j).val : ℤ)
  have inj : Function.Injective lift := by
    intro a b e
    funext j
    apply Fin.ext
    exact_mod_cast (show ((a j).val : ℤ) = ((b j).val : ℤ) from congrFun e j)
  refine ⟨(i,u), (readers (lift i) (lift i) (lift u) (lift u)).mpr ⟨rfl,rfl⟩, ?_⟩
  intro p hp
  obtain ⟨ha,hb⟩ := (readers (lift p.1) (lift i) (lift u) (lift p.2)).mp hp
  exact Prod.ext (inj ha) (inj hb.symm)
end Q484.Perimeter.U30
