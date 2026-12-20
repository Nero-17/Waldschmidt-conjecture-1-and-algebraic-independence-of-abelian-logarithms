import Q484.Curve.SectionTwelveChange
import Q484.Curve.DifferentialRowRank

namespace Q484.Curve
open Module
noncomputable section
variable {F K : Type*} [Field F] [Field K] [Algebra F K] [IsAlgClosed F] [CharZero K]
    {c n a : ℕ}

/-- Evaluate one stack on a separating derivation. -/
def sectionTwelveValues (δ : Derivation F K K)
    (w : Fin c × Fin n → Fin a → Module.Dual K (Derivation F K K)) :
    Fin c → Matrix (Fin n) (Fin a) K :=
  fun i => Matrix.of fun r j => w (i,r) j δ

theorem sectionTwelveChangeRow (hk : Algebra.trdeg F K ≤ 1)
    (δ : Derivation F K K) (u : K) (hu : δ u = 1)
    (w : Fin c × Fin n → Fin a → Module.Dual K (Derivation F K K)) :
    (sectionTwelveStack (sectionTwelveValues δ w)).rank =
      finrank K (Submodule.span K (Set.range w)) := by
  rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
  exact differential_row_rank hk δ u hu w

/-- §12.9. Both the numbering of all blocks and the separating derivation may vary.
The block bijection can include a permutation of the underlying simple factors. -/
theorem sectionTwelveChangeTotal {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hk : Algebra.trdeg F K ≤ 1)
    (δ ε : Derivation F K K) (u v : K) (hu : δ u = 1) (hv : ε v = 1)
    (e : ι ≃ κ) (c n a r : ι → ℕ) (d l b t : κ → ℕ)
    (w : ∀ i, Fin (c i) × Fin (n i) → Fin (a i) → Module.Dual K (Derivation F K K))
    (z : ∀ j, Fin (d j) × Fin (l j) → Fin (b j) → Module.Dual K (Derivation F K K))
    (gap : ∀ i, a i - r i = b (e i) - t (e i))
    (change : ∀ i,
      ∃ (P : Matrix (Fin (d (e i)) × Fin (l (e i))) (Fin (c i) × Fin (n i)) K)
        (Q : Matrix (Fin (a i)) (Fin (b (e i))) K)
        (L : Matrix (Fin (c i) × Fin (n i)) (Fin (d (e i)) × Fin (l (e i))) K)
        (R : Matrix (Fin (b (e i))) (Fin (a i)) K),
        L * P = 1 ∧ Q * R = 1 ∧
        sectionTwelveStack (sectionTwelveValues ε (z (e i))) =
          P * sectionTwelveStack (sectionTwelveValues δ (w i)) * Q) :
    (∑ i, finrank K (Submodule.span K (Set.range (w i))) * (a i - r i)) =
      ∑ j, finrank K (Submodule.span K (Set.range (z j))) * (b j - t j) := by
  apply Fintype.sum_equiv e
  intro i
  obtain ⟨P,Q,L,R,hp,hq,h⟩ := change i
  rw [← sectionTwelveChangeRow hk δ u hu (w i), ← sectionTwelveChangeRow hk ε v hv (z (e i)),
    h, sectionTwelveChangeRank _ P Q L R hp hq, gap i]

end
end Q484.Curve
