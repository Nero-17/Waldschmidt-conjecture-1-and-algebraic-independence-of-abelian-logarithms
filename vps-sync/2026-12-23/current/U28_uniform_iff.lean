import U28_atg
import JScaleTargetNetwork
namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Perimeter Real
open scoped Classical
variable {S : Type} [Fintype S] (p : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) (M : ℝ)

theorem u28_short_iff {T : ImageTarget} (h : T.ordinary) (q : S → T.Y)
    (hm : 0 ≤ M) :
    u28ExtendedCost T q D V ≤ (M : WithBot ℝ) ↔ T.cost S q D V ≤ M := by
  by_cases hv : V = 0
  · subst V
    simp [u28ExtendedCost,h.zero,hm]
  · rw [u28ExtendedCost,if_neg hv,WithBot.coe_le_coe]

theorem u28_uniform_iff :
    (0 ≤ M ∧ ∀ T ∈ completeOrdinaryTargetsN6, ∀ q : S → T.Y,
      (∀ i j, T.dist (q i) (q j) ≤ cartesianLength (p i) (p j)) →
      u28ExtendedCost T q D V ≤ (M : WithBot ℝ)) ↔
    (0 ≤ M ∧ ∀ T ∈ completeOrdinaryTargetsN6, ∀ q : S → T.Y,
      (∀ i j, T.dist (q i) (q j) ≤ cartesianLength (p i) (p j)) →
      T.cost S q D V ≤ M) := by
  constructor
  · rintro ⟨hm,h⟩
    exact ⟨hm,fun T ht q hq => (u28_short_iff D V M ht.1 q hm).mp (h T ht q hq)⟩
  · rintro ⟨hm,h⟩
    exact ⟨hm,fun T ht q hq => (u28_short_iff D V M ht.1 q hm).mpr (h T ht q hq)⟩

theorem u28_geodesic_iff :
    (0 ≤ M ∧ ∀ T ∈ n6CompleteTargets, geodesics25 T → ∀ q : S → T.Y,
      (∀ i j, T.dist (q i) (q j) ≤ cartesianLength (p i) (p j)) →
      u28ExtendedCost T q D V ≤ (M : WithBot ℝ)) ↔
    (0 ≤ M ∧ geodesicLogBound p D V M) := by
  constructor
  · rintro ⟨hm,h⟩
    exact ⟨hm,(geodesicLogBound_iff p D V hm).mpr fun T ht g q hq =>
      (u28_short_iff D V M ht.1 q hm).mp (h T ht g q hq)⟩
  · rintro ⟨hm,h⟩
    exact ⟨hm,fun T ht g q hq => (u28_short_iff D V M ht.1 q hm).mpr
      ((geodesicLogBound_iff p D V hm).mp h T ht g q hq)⟩
#print axioms u28_uniform_iff
#print axioms u28_geodesic_iff
end Q484.Unnumbered20
