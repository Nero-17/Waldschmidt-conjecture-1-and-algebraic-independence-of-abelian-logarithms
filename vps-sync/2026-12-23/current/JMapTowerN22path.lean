import Q484.Crystal.Connection
import Q484.Crystal.TraceTransportRecurrence

namespace Q484.Crystal
open PowerSeries

def n22Long {R : Type*} [CommRing R] (a : Fin 5 → R) : WeierstrassCurve R :=
  ⟨a 0, a 1, a 2, a 3, a 4⟩

/-- Equality modulo the uniformizer gives integral slopes even at two.
The indices are in long coefficient order 1,2,3,4,6. -/
theorem n22IntegralPath {R : Type*} [CommRing R] (a₀ a : Fin 5 → R) (π : R)
    (same : ∀ i, π ∣ a i - a₀ i) (good : IsUnit (n22Long a₀).Δ) :
    ∃ d : Fin 5 → R, (∀ i, a₀ i + π * d i = a i) ∧
      ∀ t : PowerSeries R, constantCoeff t = 0 →
        IsUnit (n22Long (fun i => C (a₀ i) + t * C (d i))).Δ ∧
        ∀ ev : PowerSeries R →+* R, (∀ x, ev (C x) = x) → ev t = π →
          (n22Long (fun i => C (a₀ i) + t * C (d i))).map ev = n22Long a := by
  choose d hd using same
  have he : ∀ i, a₀ i + π * d i = a i := by
    intro i
    rw [← hd i, add_comm, sub_add_cancel]
  refine ⟨d, he, ?_⟩
  intro t ht
  constructor
  · apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [← WeierstrassCurve.map_Δ]
    simpa [n22Long, WeierstrassCurve.map, ht] using good
  · intro ev hc hp
    simp [n22Long, WeierstrassCurve.map, hc, hp, he]

theorem n22Horizontal {K : Type*} [Field K] [CharZero K]
    (A B A' B' X Y b : K) (hΔ : A^3 - 27*B^2 ≠ 0)
    (hE : Y^2 = 4*X^3 - A*X - B) :
    let α := (-A^2*A' + 18*B*B') / (4*(A^3 - 27*B^2))
    let β := (-6*A*B' + 9*A'*B) / (2*(A^3 - 27*B^2))
    Matrix.trace !![α, β; -A*β/12, -α] = 0 ∧
    2*Y*(β*(6*X^2 - A/2)*b - (3*α + 3*β*X)*Y) =
      (12*X^2 - A)*(β*Y*b - 2*β*X^2 - 2*α*X + A*β/3) - A'*X - B' := by
  intro α β
  obtain ⟨ha,hb⟩ := connectionRates A B A' B' α β hΔ rfl rfl
  exact ⟨by simp [Matrix.trace, Fin.sum_univ_two], transportTangent A B A' B' X Y α β b hE ha hb⟩

end Q484.Crystal
