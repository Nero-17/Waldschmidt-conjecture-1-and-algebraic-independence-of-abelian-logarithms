import Q484.SignedFull.KatoPointProjection32
import Q484.SignedFull.KatoPointLift33

namespace Q484.Signed
open Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
open scoped Classical
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)

set_option maxHeartbeats 2600000 in
theorem katoPointTower34 (p : ℕ) [Fact p.Prime] {W : WeierstrassCurve.Affine ℚ}
    [Algebra Ω ℂ] (betti : CurveBetti W Ω) :
    letI : DecidableEq Ω := Classical.typeDecidableEq Ω
    letI : TopologicalSpace (Point (W.baseChange Ω)) := ⊥
    letI : DiscreteTopology (Point (W.baseChange Ω)) := ⟨rfl⟩
    letI := katoPointAction30 W
    let E := Point (W.baseChange Ω)
    let M := ↥(katoTateActual28 p E)
    ContinuousSMul Γ₀ M ∧
      (∀ n : ℕ, Finite (killedBy (p^n) E) ∧
        Function.Surjective (katoPointProjection33 p E n) ∧
        Continuous (katoPointProjection33 p E n) ∧
        (∀ (g : Γ₀) (t : M), katoPointProjection33 p E n (g • t) =
          g • katoPointProjection33 p E n t) ∧
        (∀ t : M, katoPointDown32 p n E (katoPointProjection33 p E (n+1) t) =
          katoPointProjection33 p E n t) ∧
        (∀ (g : Γ₀) (x : killedBy (p^(n+1)) E),
          katoPointDown32 p n E (g • x) = g • katoPointDown32 p n E x)) ∧
      (∀ t : M, (∀ n, katoPointProjection33 p E n t = 0) ↔ t = 0) := by
  letI : DecidableEq Ω := Classical.typeDecidableEq Ω
  letI : TopologicalSpace (Point (W.baseChange Ω)) := ⊥
  letI : DiscreteTopology (Point (W.baseChange Ω)) := ⟨rfl⟩
  letI := katoPointAction30 W
  have layers := katoPointProjection32 p betti
  refine ⟨(layers 0).2.1, ?_, ?_⟩
  · intro n
    exact ⟨(layers n).1, katoPointProjectionSurj33 p betti n, (layers n).2.2⟩
  · intro t
    constructor
    · intro h
      apply katoTateDetect28 p (Point (W.baseChange Ω)) t
      intro n
      exact congrArg (fun x : killedBy (p^n) (Point (W.baseChange Ω)) => x.val) (h n)
    · rintro rfl n
      exact map_zero _

#print axioms katoPointTower34
end Q484.Signed
