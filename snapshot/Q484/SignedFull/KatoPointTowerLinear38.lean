import Q484.SignedFull.KatoTowerBasisLinear37
import Q484.SignedFull.KatoPointTower34

namespace Q484.Signed
open Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
open scoped Classical
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)

set_option maxHeartbeats 3000000 in
theorem katoPointTowerLinear38 (p : ℕ) [Fact p.Prime]
    {W : WeierstrassCurve.Affine ℚ} [Algebra Ω ℂ] (betti : CurveBetti W Ω) :
    letI : DecidableEq Ω := Classical.typeDecidableEq Ω
    letI : TopologicalSpace (Point (W.baseChange Ω)) := ⊥
    letI : DiscreteTopology (Point (W.baseChange Ω)) := ⟨rfl⟩
    letI := katoPointAction30 W
    let M := ↥(katoTateActual28 p (Point (W.baseChange Ω)))
    ∀ (G : ℕ → Subgroup Γ₀)
      (d : ∀ n, katoHOne22 (G (n+1)) M →+ katoHOne22 (G n) M)
      [Module ℤ_[p] (katoCompatible22 (A := fun n => katoHOne22 (G n) M) d)]
      {B : Type} [AddCommGroup B] [Module ℤ_[p] B]
      (f : B →+ katoCompatible22 (A := fun n => katoHOne22 (G n) M) d)
      (a : ℤ_[p]) (x : B), f (a • x) = a • f x := by
  letI : DecidableEq Ω := Classical.typeDecidableEq Ω
  letI : TopologicalSpace (Point (W.baseChange Ω)) := ⊥
  letI : DiscreteTopology (Point (W.baseChange Ω)) := ⟨rfl⟩
  letI := katoPointAction30 W
  letI : ContinuousSMul Γ₀ (katoTateActual28 p (Point (W.baseChange Ω))) :=
    (katoPointTower34 p betti).1
  dsimp only
  intro G d _ B _ _ f a x
  exact katoTowerBasisLinear37 p (katoPointBasis30 p betti)
    (G := fun n => ↥(G n)) d f a x

#print axioms katoPointTowerLinear38
end Q484.Signed
