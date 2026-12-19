import Q484.JointCrystal.CurvePureTower
import Q484.SignedFull.KatoTateFinite29

namespace Q484.Signed
open Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
local notation "Ω" => AlgebraicClosure ℚ

variable (p : ℕ) [Fact p.Prime] {W : WeierstrassCurve.Affine ℚ}
    [DecidableEq Ω] [Algebra Ω ℂ]

noncomputable def katoPointBasis30 (betti : CurveBetti W Ω) (n : ℕ) :
    killedBy (p ^ n) (Point (W.baseChange Ω)) ≃+ ZMod (p ^ n) × ZMod (p ^ n) :=
  betti.basis (p ^ n) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

theorem katoPointFinite30 (betti : CurveBetti W Ω) (n : ℕ) :
    Finite (killedBy (p ^ n) (Point (W.baseChange Ω))) :=
  katoTateFinite29 p (katoPointBasis30 p betti) n

#print axioms katoPointFinite30
end Q484.Signed
