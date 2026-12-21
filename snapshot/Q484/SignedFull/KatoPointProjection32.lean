import Q484.SignedFull.KatoPointDown32
import Q484.SignedFull.KatoPointContinuous30
import Q484.SignedFull.KatoTateAction29
import Q484.SignedFull.KatoTateContinuous29

namespace Q484.Signed
open Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)

set_option maxHeartbeats 1200000 in
theorem katoPointProjection32 (p : ℕ) [Fact p.Prime] {W : WeierstrassCurve.Affine ℚ}
    [DecidableEq Ω] [Algebra Ω ℂ] [TopologicalSpace (Point (W.baseChange Ω))]
    [DiscreteTopology (Point (W.baseChange Ω))] (betti : CurveBetti W Ω) (n : ℕ) :
    letI := katoPointAction30 W
    let E := Point (W.baseChange Ω)
    let M := ↥(katoTateActual28 p E)
    Finite (killedBy (p^n) E) ∧ ContinuousSMul Γ₀ M ∧
      Continuous (fun t : M => t.val n) ∧
      (∀ (g : Γ₀) (t : M), (g • t).val n = g • t.val n) ∧
      (∀ t : M, katoPointDown32 p n E (t.val (n+1)) = t.val n) ∧
      (∀ (g : Γ₀) (x : killedBy (p^(n+1)) E),
        katoPointDown32 p n E (g • x) = g • katoPointDown32 p n E x) := by
  letI := katoPointAction30 W
  letI : ContinuousSMul Γ₀ (Point (W.baseChange Ω)) := katoPointContinuous30 W
  refine ⟨katoPointFinite30 p betti n,
    katoTateContinuous29 p Γ₀ (Point (W.baseChange Ω)) (fun g t k => katoTateProj_smul29 p k g t),
    (continuous_apply n).comp continuous_subtype_val, fun _ _ => rfl,
    katoPointDown32_compat p n, ?_⟩
  intro g x
  apply Subtype.ext
  exact (map_nsmul (Point.map (W' := W) g.toAlgHom) p x.val).symm

#print axioms katoPointProjection32
end Q484.Signed
