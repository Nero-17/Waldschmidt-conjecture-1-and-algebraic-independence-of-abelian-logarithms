import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Data.Matrix.Basic

namespace Q484.Height
noncomputable section

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A B : Type*}

/-- Field generated over the chosen algebraic base by all transported H¹ entries. -/
def n29PeriodField (k : Subfield K) (X : A → Matrix ι ι K) : Subfield K :=
  Subfield.closure ((k : Set K) ∪ {z | ∃ a i j, X a i j = z})

theorem n29PeriodBase (k : Subfield K) (X : A → Matrix ι ι K) :
    k ≤ n29PeriodField k X := by
  intro z hz
  exact Subfield.subset_closure (Or.inl hz)

private theorem n29MulEntries (L : Subfield K) (U V : Matrix ι ι K)
    (u : ∀ i j, U i j ∈ L) (v : ∀ i j, V i j ∈ L) :
    ∀ i j, (U * V) i j ∈ L := by
  intro i j
  rw [Matrix.mul_apply]
  exact L.sum_mem fun t _ => L.mul_mem (u i t) (v t j)

/-- Functoriality for the transported endomorphism indexed by f a gives
the intertwining identity. The inverse comparison recovers X a. -/
theorem n29PeriodLE (k : Subfield K) (X : A → Matrix ι ι K) (Y : B → Matrix ι ι K)
    (P Q : Matrix ι ι K) (p : ∀ i j, P i j ∈ k) (q : ∀ i j, Q i j ∈ k)
    (inv : Q * P = 1) (f : A → B) (h : ∀ a, P * X a = Y (f a) * P) :
    n29PeriodField k X ≤ n29PeriodField k Y := by
  apply Subfield.closure_le.mpr
  rintro z (hz | ⟨a, i, j, rfl⟩)
  · exact n29PeriodBase k Y hz
  have e : X a = Q * (Y (f a) * P) := by rw [← h a, ← mul_assoc, inv, one_mul]
  have y : ∀ r s, Y (f a) r s ∈ n29PeriodField k Y := by
    intro r s
    exact Subfield.subset_closure (Or.inr ⟨f a, r, s, rfl⟩)
  rw [e]
  exact n29MulEntries _ Q _ (fun r s => n29PeriodBase k Y (q r s))
    (n29MulEntries _ _ P y (fun r s => n29PeriodBase k Y (p r s))) i j

theorem n29Isog (k : Subfield K) (X : A → Matrix ι ι K) (Y : B → Matrix ι ι K)
    (P Q : Matrix ι ι K) (p : ∀ i j, P i j ∈ k) (q : ∀ i j, Q i j ∈ k)
    (leftInv : Q * P = 1) (rightInv : P * Q = 1)
    (f : A ≃ B) (h : ∀ a, P * X a = Y (f a) * P) :
    n29PeriodField k X = n29PeriodField k Y := by
  refine le_antisymm (n29PeriodLE k X Y P Q p q leftInv f h)
    (n29PeriodLE k Y X Q P q p rightInv f.symm ?_)
  intro b
  have e := h (f.symm b)
  rw [f.apply_symm_apply] at e
  calc
    Q * Y b = Q * (Y b * P) * Q := by rw [mul_assoc Q, mul_assoc, rightInv, mul_one]
    _ = X (f.symm b) * Q := by rw [← e, ← mul_assoc, leftInv, one_mul]

end
end Q484.Height
