import Q484.SignedDirection.DirectionCommonUnit
import Q484.SignedFull.Projection

namespace Q484.Signed
open PowerSeries

theorem directionCommonLead {p : ℕ} [Fact p.Prime]
    {L : Type} [Field L] (φ : ℤ_[p] →+* L)
    (V : Fin 2 → PowerSeries L) (u : (PowerSeries ℤ_[p])ˣ)
    (r : ℕ) (low : ∀ k < r, signedRowCoeff k V = 0) :
    let A := fun i => V i * PowerSeries.map φ (u : PowerSeries ℤ_[p])
    (∀ k < r, signedRowCoeff k A = 0) ∧
    ∃ w : ℤ_[p]ˣ, signedRowCoeff r A = φ (w : ℤ_[p]) • signedRowCoeff r V := by
  intro A
  have scale (k : ℕ) (hk : k ≤ r) :
      signedRowCoeff k A = φ (constantCoeff (u : PowerSeries ℤ_[p])) • signedRowCoeff k V := by
    funext i
    change coeff k (V i * PowerSeries.map φ (u : PowerSeries ℤ_[p])) = _ * coeff k (V i)
    rw [coeff_mul, Finset.sum_eq_single (k,0)]
    · simp [coeff_map, mul_comm]
    · intro x hx hne
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have lt : x.1 < r := by
        have hpair : x.1 ≠ k ∨ x.2 ≠ 0 := by
          by_contra! h
          exact hne (Prod.ext h.1 h.2)
        omega
      have hz : coeff x.1 (V i) = 0 := congrFun (low x.1 lt) i
      simp [hz]
    · simp
  refine ⟨fun k hk => ?_, Units.map (constantCoeff : PowerSeries ℤ_[p] →+* ℤ_[p]).toMonoidHom u, scale r le_rfl⟩
  rw [scale k hk.le, low k hk, smul_zero]

#print axioms directionCommonLead
end Q484.Signed
