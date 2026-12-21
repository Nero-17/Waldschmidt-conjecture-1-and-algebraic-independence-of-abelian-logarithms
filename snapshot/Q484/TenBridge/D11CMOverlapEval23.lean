import Q484.TenBridge.D11CMGlue23

namespace Q484.TenBridge
open Q484.Geometry Q484.Local Q484.Curve Q484.Rank MvPolynomial
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
variable {R : Type*} [CommRing R] [Algebra Ω R]

def d11CMread23 {y : Bool} (v : D11CMRing23 y →ₐ[Ω] R) (j : Fin 2) : R :=
  v (Ideal.Quotient.mkₐ Ω (d11CMideal23 y) (X j))

theorem d11CMreadPull23 {y : Bool} (v : D11CMRing23 y →ₐ[Ω] R) (j : Fin 2) :
    d11CMread23 (v.comp (d11CMpull23 y)) j =
    (if y then ![algebraMap Ω R algebraicI * d11CMread23 v 0,
      -algebraMap Ω R algebraicI * d11CMread23 v 1]
    else ![-d11CMread23 v 0, algebraMap Ω R algebraicI * d11CMread23 v 1]) j := by
  let q := Ideal.Quotient.mkₐ Ω (d11CMideal23 y)
  have ha : v (q (C algebraicI)) = algebraMap Ω R algebraicI :=
    (v.comp q).commutes algebraicI
  have he : d11CMread23 (v.comp (d11CMpull23 y)) j =
      v (q (d11CMpoly23 y (X j))) := rfl
  rw [he]
  cases y <;> fin_cases j <;> simp [d11CMpoly23, ha] <;> rfl

theorem d11CMoverlapEval23 (v : D11CMRing23 false →ₐ[Ω] R)
    (w : D11CMRing23 true →ₐ[Ω] R)
    (h₁ : d11CMread23 v 0 * d11CMread23 w 1 = d11CMread23 w 0)
    (h₂ : d11CMread23 v 1 * d11CMread23 w 1 = 1) :
    d11CMread23 (v.comp (d11CMpull23 false)) 0 *
      d11CMread23 (w.comp (d11CMpull23 true)) 1 =
        d11CMread23 (w.comp (d11CMpull23 true)) 0 ∧
    d11CMread23 (v.comp (d11CMpull23 false)) 1 *
      d11CMread23 (w.comp (d11CMpull23 true)) 1 = 1 := by
  simpa [d11CMreadPull23] using d11CMtransition23 R _ _ _ _ h₁ h₂

#print axioms d11CMoverlapEval23
end
end Q484.TenBridge
