import Q484.JointCrystal.Entry75Lift
import Q484.JointCrystal.Entry75PullGeometry
import Q484.JointCrystal.Entry75DifferenceDegree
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

set_option maxHeartbeats 3000000
theorem entry75Geometric [IsAlgClosed K] [IsAlgClosed F] [DecidableEq F]
    (action : CurveAction r s e f v A)
    (E : WeierstrassCurve F) [E.IsElliptic] (α : AddMonoid.End E.toAffine.Point)
    (lift : LiftShortAction E α A) (ns : ∀ n : ℤ, ∃ x, α x ≠ n • x)
    (deg : AddMonoid.End E.toAffine.Point → ℕ)
    (degrees : ∀ [DecidableEq E.toAffine.FunctionField] (atlas : TraceAtlas E.toAffine)
      (β : AddMonoid.End E.toAffine.Point)
      (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
      (G : Module.End F (transportH1 E)), tracePullEval atlas β u → transportCohomRealizes E E u G →
      (transportCohomMatrix E E G).det = (deg β:F))
    (s' : Basis (Fin 2) K N)
    (alg : ∀ i j, LinearMap.toMatrix s' s (LinearMap.id : N →ₗ[K] N) i j ∈ Set.range (algebraMap F K))
    (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : J → K)
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (data : CurveFullWindowInput e₀ (scaledMarks (a : K) l g) L⁻¹ U (rawFrame U D m)) :
    entry75SumStatement F (LinearMap.toMatrix s' s' v)
      ((((deg α:ℤ) + 1 - deg (α - 1)) : ℤ):F) (deg α:F) (originalMarks l g) := by
  refine entry75Lift action E α lift (entry75PullGeometry E α ns) (deg α) (deg (α - 1))
    ?_ s' alg a ha l g e₀ U D m hu hd data
  intro inst atlas u G eval act
  refine ⟨degrees atlas α u G eval act, ?_⟩
  have ev : tracePullEval atlas (α - (0:ℤ) • 1) u := by
    refine (congrArg (fun β => tracePullEval atlas β u) ?_).mpr eval
    ext P
    change α P - (0:ℤ) • P = α P
    simp
  obtain ⟨B, w, ew, diff⟩ := entry75StepGeometry E α ns atlas 0 u ev 1 (Or.inl rfl)
  simp only [zero_add, one_smul] at ew diff
  obtain ⟨act', det⟩ := entry75DifferenceDegree E (v:=w) act diff
  exact det.symm.trans (degrees B (α - 1) w (G - 1) ew act')

#print axioms entry75Geometric
end Q484.JointCrystal

