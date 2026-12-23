import N49RankSpecialize
import Q484.Curve.SectionTwelveChangeTotal

namespace Q484.Curve
open Module
variable {F K : Type*} [Field F] [Field K] [Algebra F K] [IsAlgClosed F] [CharZero K]

/- Apply n49EmbeddedJetCost at the first-order simplicity test in N49Jets.
Replace σ and τ by the two transcendental-point evaluations on K, each
shared across every block. Supply δ, ε, u, v and their normalization from
the local parameters, w,z from the differential rows, and e, gap, change
from the actual relabeling and split basis changes. Recheck that call
once these geometric inputs and the trdeg bound are available. -/
theorem n49EmbeddedJetCost {A B : Type*} [Field A] [Field B]
    (σ : K →+* A) (τ : K →+* B) {ι κ : Type*} [Fintype ι] [Fintype κ]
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
    let x := fun i => ((sectionTwelveStack (sectionTwelveValues δ (w i))).map σ).rank
    let y := fun j => ((sectionTwelveStack (sectionTwelveValues ε (z j))).map τ).rank
    (∀ i, x i = finrank K (Submodule.span K (Set.range (w i)))) ∧
    (∀ j, y j = finrank K (Submodule.span K (Set.range (z j)))) ∧
    (∑ i, x i * (a i - r i)) = (∑ j, y j * (b j - t j)) ∧
    (2 ≤ (∑ i, x i * (a i - r i)) ↔ 2 ≤ (∑ j, y j * (b j - t j))) := by
  intro x y
  have hx : ∀ i, x i = finrank K (Submodule.span K (Set.range (w i))) :=
    fun i => (Q484.N49.rankSpecialize σ
      (sectionTwelveStack (sectionTwelveValues δ (w i)))).trans
      (sectionTwelveChangeRow hk δ u hu (w i))
  have hy : ∀ j, y j = finrank K (Submodule.span K (Set.range (z j))) :=
    fun j => (Q484.N49.rankSpecialize τ
      (sectionTwelveStack (sectionTwelveValues ε (z j)))).trans
      (sectionTwelveChangeRow hk ε v hv (z j))
  have cost : (∑ i, x i * (a i - r i)) = (∑ j, y j * (b j - t j)) := by
    simp only [hx, hy]
    exact sectionTwelveChangeTotal hk δ ε u v hu hv e c n a r d l b t w z gap change
  exact ⟨hx, hy, cost, by rw [cost]⟩

end Q484.Curve
