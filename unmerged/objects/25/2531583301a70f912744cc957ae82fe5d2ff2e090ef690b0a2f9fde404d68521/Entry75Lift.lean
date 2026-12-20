import Q484.JointCrystal.Entry75Count
import Q484.JointCrystal.Entry75Integral
import Q484.JointCrystal.Entry75Gauge
import Q484.JointCrystal.Entry75Variables
import Q484.JointCrystal.Entry75Difference
import Q484.CrystalFull.TransportExact
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Height Q484.Criterion Q484.Readout MvPolynomial Module
variable {I K F : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
  [Field F] [CharZero F] [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
  {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {r : Basis (Fin 2) K M} {s : Basis (Fin 2) K N} {e : M ≃ₗ[K] N}
  {f : M →ₗ[K] M} {v : N →ₗ[K] N} {A : Matrix (Fin 2) (Fin 2) F}
local notation "J" => PairIndex I
local notation "T" => LinearMap.toMatrix s s v
local notation "L" => LinearMap.toMatrix r s e.toLinearMap

theorem entry75Lift [IsAlgClosed K] [IsAlgClosed F] [DecidableEq F]
    (action : CurveAction r s e f v A)
    (E : WeierstrassCurve F) [E.IsElliptic] (α : AddMonoid.End E.toAffine.Point)
    (lift : LiftShortAction E α A) (diff : Entry75PullDiff E α)
    (d b : ℕ)
    (degrees : ∀ [DecidableEq E.toAffine.FunctionField] (atlas : TraceAtlas E.toAffine)
      (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
      (G : Module.End F (transportH1 E)), tracePullEval atlas α u → transportCohomRealizes E E u G →
      (transportCohomMatrix E E G).det = (d:F) ∧ (1 - transportCohomMatrix E E G).det = (b:F))
    (s' : Basis (Fin 2) K N)
    (alg : ∀ i j, LinearMap.toMatrix s' s (LinearMap.id : N →ₗ[K] N) i j ∈ Set.range (algebraMap F K))
    (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : J → K)
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (data : CurveFullWindowInput e₀ (scaledMarks (a : K) l g) L⁻¹ U (rawFrame U D m)) :
    entry75SumStatement F (LinearMap.toMatrix s' s' v) (((d:ℤ) + 1 - b : ℤ):F) (d:F) (originalMarks l g) := by
  have sep := entry75Difference E lift diff (fun u fin => transport_exact u fin)
  obtain ⟨inst, atlas, u, G, hu', hG, _, tr, det⟩ := lift.trace_det
  letI := inst
  obtain ⟨hd', hb⟩ := degrees atlas u G hu' hG
  have ht := entry75CountTrace _ hd' hb
  exact entry75Sum (entry75Integral action ((d:ℤ) + 1 - b) d sep (tr.trans ht) (det.trans hd')
    s' alg a ha l g e₀ U D m hu hd data)

#print axioms entry75Lift
end Q484.JointCrystal

