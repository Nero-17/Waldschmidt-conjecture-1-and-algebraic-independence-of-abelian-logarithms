import Q484.HeightFull.GridPhysicalValues

namespace Q484.Height.MarkedProjection
open WeierstrassCurve.Affine
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    (W : WeierstrassCurve.Affine K)
    {I : Type} {J : I → Type} {n : ℕ}
local notation "Pt" => Point (W.baseChange L)

/-- A division relation in the vector extension identifies the second coordinate
even when the first coordinate has been shifted by a period. -/
theorem gridVectorDivision {T : Type} [AddCommGroup T]
    (expV : (ℂ × ℂ) →+ T)
    (vertical : ∀ c, expV (0,c) = 0 → c = 0)
    {N k : ℕ} [NeZero N] {z t q r a b : ℂ}
    (period : expV (a,b) = 0)
    (ez : N * z = k * q + a) (et : N * t = k * r + b)
    (Y : T) (division : N • Y = k • expV (q,r))
    (B : L) (ζ : ℂ → ℂ)
    (chart : expV (z,algebraMap L ℂ B + ζ z) = Y) :
    algebraMap L ℂ B = t - ζ z := by
  have hv : N • expV (z,t) = k • expV (q,r) := by
    rw [← map_nsmul, ← map_nsmul]
    have h : N • (z,t) = k • (q,r) + (a,b) := by
      ext <;> simp [nsmul_eq_mul,ez,et]
    rw [h,map_add,period,add_zero]
  have he : N • ((z,algebraMap L ℂ B + ζ z) - (z,t)) =
      (0,(N:ℂ) * (algebraMap L ℂ B + ζ z - t)) := by
    ext <;> simp [nsmul_eq_mul]
  have h := vertical ((N:ℂ) * (algebraMap L ℂ B + ζ z - t)) (by
    rw [← he,map_nsmul,map_sub,chart,smul_sub,division,hv,sub_self])
  exact eq_sub_iff_add_eq.mpr (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (Nat.cast_ne_zero.mpr (NeZero.ne N))))

theorem gridPhysicalSecond (E : EllipticChart J) (A : FrameForms J n) (p : Fin n → ℂ)
    (m N : ℕ) (Q : I → Pt) (P : ∀ i, J i → Pt) (B B' : I → L) (c : ∀ i, J i → L)
    (grid : GridValues (algebraMap L ℂ) (gridPhysical W m N Q P B c) A E p)
    (second : ∀ i, algebraMap L ℂ (B' i) = A.t i p - E.ζ (A.z i p)) :
    B = B' := by
  funext i
  apply (algebraMap L ℂ).injective
  exact (grid.second i).trans (second i).symm

#print axioms gridVectorDivision
#print axioms gridPhysicalSecond
end Q484.Height.MarkedProjection
