import Mathlib

namespace Q484.Curve
open Module
noncomputable section
variable {K α β γ δ : Type*} [Field K] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- §12.9. The change may also identify two differently indexed row or column spaces. -/
theorem sectionTwelveChangeRank [DecidableEq α] [DecidableEq β]
    (X : Matrix α β K) (P : Matrix γ α K) (Q : Matrix β δ K)
    (L : Matrix α γ K) (R : Matrix δ β K) (hl : L * P = 1) (hr : Q * R = 1) :
    (P * X * Q).rank = X.rank := by
  apply le_antisymm ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
  have eq : L * (P * X * Q) * R = X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.one_mul, Matrix.mul_assoc, hr,
      Matrix.mul_one]
  have h := (show (L * (P * X * Q) * R).rank ≤ (P * X * Q).rank from
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
  rwa [eq] at h

/-- In the differential stack a copy index labels each group of rows. -/
def sectionTwelveStack {c n a : ℕ} (X : Fin c → Matrix (Fin n) (Fin a) K) :
    Matrix (Fin c × Fin n) (Fin a) K := Matrix.of fun i j => X i.1 i.2 j

private theorem stackedLeftLe {c n a : ℕ} (X : Fin c → Matrix (Fin n) (Fin a) K)
    (P : Matrix (Fin n) (Fin n) K) :
    (sectionTwelveStack (fun i => P * X i)).rank ≤ (sectionTwelveStack X).rank := by
  let L : Matrix (Fin c × Fin n) (Fin c × Fin n) K :=
    Matrix.of fun u v => if v.1 = u.1 then P u.2 v.2 else 0
  have h : sectionTwelveStack (fun i => P * X i) = L * sectionTwelveStack X := by
    ext ⟨i,r⟩ j
    simp [sectionTwelveStack, L, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul]
  rw [h]
  exact Matrix.rank_mul_le_right _ _

theorem sectionTwelveChangeCopies {c n a b : ℕ}
    (X : Fin c → Matrix (Fin n) (Fin a) K) (Y : Fin c → Matrix (Fin n) (Fin b) K)
    (P : Matrix (Fin n) (Fin n) K) (Q : Matrix (Fin a) (Fin b) K)
    (R : Matrix (Fin b) (Fin a) K) (hp : IsUnit P) (hr : Q * R = 1)
    (change : ∀ i, Y i = P * X i * Q) :
    (sectionTwelveStack Y).rank = (sectionTwelveStack X).rank := by
  obtain ⟨u,rfl⟩ := hp
  let Z := fun i => u.val * X i
  have h : sectionTwelveStack Y = sectionTwelveStack Z * Q := by
    ext ⟨i,r⟩ j
    simp only [sectionTwelveStack, Matrix.of_apply, change, Matrix.mul_apply, Z]
  have right : (sectionTwelveStack Y).rank = (sectionTwelveStack Z).rank := by
    rw [h]
    refine le_antisymm (Matrix.rank_mul_le_left _ _) ?_
    have h' := Matrix.rank_mul_le_left (sectionTwelveStack Z * Q) R
    rwa [Matrix.mul_assoc, hr, Matrix.mul_one] at h'
  rw [right]
  refine le_antisymm (stackedLeftLe X u.val) ?_
  have h' := stackedLeftLe Z (↑u⁻¹)
  have inv : (fun i => (↑u⁻¹ : Matrix (Fin n) (Fin n) K) * Z i) = X := by
    funext i
    change (↑u⁻¹ : Matrix (Fin n) (Fin n) K) * ((↑u : Matrix (Fin n) (Fin n) K) * X i) = X i
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rwa [inv] at h'

/-- The sum for a single simple factor, with all its copies, is independent of the
numbering of the split blocks and simultaneous two-sided changes of their bases. -/
theorem sectionTwelveChangeSum {σ τ : Type*} [Fintype σ] [Fintype τ]
    {c n m : ℕ} (a : σ → ℕ) (b : τ → ℕ) (e : σ ≃ τ)
    (X : ∀ s, Fin c → Matrix (Fin n) (Fin (a s)) K)
    (Y : ∀ t, Fin c → Matrix (Fin n) (Fin (b t)) K)
    (change : ∀ s, a s = b (e s) ∧
      ∃ (P : Matrix (Fin n) (Fin n) K) (Q : Matrix (Fin (a s)) (Fin (b (e s))) K)
        (R : Matrix (Fin (b (e s))) (Fin (a s)) K),
        IsUnit P ∧ Q * R = 1 ∧ ∀ i, Y (e s) i = P * X s i * Q) :
    (∑ s, (sectionTwelveStack (X s)).rank * (a s - m * n)) =
      ∑ t, (sectionTwelveStack (Y t)).rank * (b t - m * n) := by
  apply Fintype.sum_equiv e
  intro s
  obtain ⟨eq,P,Q,R,hp,hr,h⟩ := change s
  exact congrArg₂ Nat.mul (sectionTwelveChangeCopies (X s) (Y (e s)) P Q R hp hr h).symm
    (congrArg (fun w => w - m * n) eq)

end
end Q484.Curve
