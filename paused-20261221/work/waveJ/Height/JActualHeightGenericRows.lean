import JActualHeightCanonicalLift
namespace Q484.Crystal
open Q484.CrystalFull
set_option maxHeartbeats 5500000

theorem actualGenericRows {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point)
    (P F : Matrix (Fin 2) (Fin 2) K) (lift : LiftShortAction E a P)
    (rows : ∀ [dec : DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
      (u : E.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField),
      tracePullEval A a u → ∀ i : Fin 2,
      transportGenericPull E.toAffine E.toAffine u
        (if i = 0 then (1,0) else (0,1)) (F i 0,F i 1)) :
    P = traceGauge (-(E.b₂/12)) * F * traceGauge (E.b₂/12) := by
  obtain ⟨de,A,u,T,ev,real,eq⟩ := lift
  have hT : transportCohomMatrix E E T = F := by
    ext i j
    have h := transport_generic_pull_unique E.toAffine E.toAffine u
      (real (if i = 0 then (1,0) else (0,1))) (@rows de A u ev i)
    fin_cases i <;> fin_cases j
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  rw [eq,hT]

theorem actualGenericCrystallineRows {R K : Type} [CommRing R] [Field K]
    [CharZero K] [DecidableEq K] [Algebra R K]
    {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    (H : WeierstrassCurve.Affine R) [H.IsElliptic] (hv : ¬ IsUnit (p:R))
    (c : TraceFrobRelated p 1 H H) :
    let E := H.map (algebraMap R K)
    let F := (c.matrix hv).map (algebraMap R K)
    ∀ (a : AddMonoid.End E.toAffine.Point) (P : Matrix (Fin 2) (Fin 2) K),
      LiftShortAction E a P →
      (∀ [dec : DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
        (u : E.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField),
        tracePullEval A a u → ∀ i : Fin 2,
        transportGenericPull E.toAffine E.toAffine u
          (if i = 0 then (1,0) else (0,1)) (F i 0,F i 1)) →
      P = traceGauge (-(E.b₂/12)) * F * traceGauge (E.b₂/12) := by
  intro E F a P h t
  exact actualGenericRows E a P F h t
end Q484.Crystal
