import Q484.CrystalFull.TransportShortNormalized
import Q484.CrystalFull.TransportEventualCommute

namespace Q484.Crystal
open MvPowerSeries Filter
universe u
variable {R K σ : Type u} [CommRing R] [IsDomain R] [CharZero R] [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] [Fintype σ]
    {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [Algebra ℤ_[p] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries σ R)}) (MvPowerSeries σ R)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 5500000

theorem transport_short_eventual
    (A : WeierstrassCurve.Affine (MvPowerSeries σ R)) [A.IsElliptic]
    (hq : 1 < p^r) (hc : ∀ x : R, x^(p^r)-x ∈ Ideal.span {(p:R)})
    (hx : ¬ IsUnit (p:R))
    (hu : ¬ IsUnit (p:MvPowerSeries σ R)) (hv : ¬ IsUnit (p:traceTransportBall K))
    (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hp : 1 < (p:ℝ)) (hπ : ‖(p:K)‖ = 1/(p:ℝ)) :
    let W := A.map (traceIntegralConstant f hf)
    let E := fun t : {x : σ → K // ∀ i, ‖x i‖ < 1} => A.map (traceIntegralEval f hf t.val t.property)
    let M := fun i : σ => (traceCompleteConnection A hu
      ((pderiv i : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)).restrictScalars ℤ_[p])).map
        (MvPowerSeries.map f)
    ∃ P B : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K),
      P.map constantCoeff = 1 ∧ B.map constantCoeff = 1 ∧ P * B = 1 ∧ B * P = 1 ∧
      (∀ i, P.map (pderiv i) = M i * P) ∧ (∀ i, B.map (pderiv i) = -(B * M i)) ∧
      (∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 (((p^r:ℕ) : ℝ) * d.degree) ∧
        ‖coeff d (B i j)‖ ≤ max 1 (((p^r:ℕ) : ℝ) * d.degree)) ∧
      ∃ k : TraceFrobRelated p r W W, ∃ U : Matrix (Fin 2) (Fin 2) K,
      U * (k.matrix hv).map (traceTransportBall K).subtype = 1 ∧
      (k.matrix hv).map (traceTransportBall K).subtype * U = 1 ∧
      ∀ s t : {x : σ → K // ∀ i, ‖x i‖ < 1},
      let L := traceGauge (transportShortEntry (E t)) * P.map (traceTransportValue t.val) *
        B.map (traceTransportValue s.val) * traceGauge (-transportShortEntry (E s))
      let C := traceGauge (transportShortEntry (E s)) * P.map (traceTransportValue s.val) *
        B.map (traceTransportValue t.val) * traceGauge (-transportShortEntry (E t))
      L * C = 1 ∧ C * L = 1 ∧ C = L⁻¹ ∧ C.det = 1 ∧
      ∀ α Pi₀ : Matrix (Fin 2) (Fin 2) K,

        (∀ᶠ n : ℕ in atTop, ∀ a : TraceFrobRelated p (r*n) (E s) W,
          let S := (a.matrix hv).map (traceTransportBall K).subtype * traceGauge (-transportShortEntry (E s))
          S * Pi₀ = α * S) →
        C⁻¹ * Pi₀ * C = traceGauge (transportShortEntry (E t)) * P.map (traceTransportValue t.val) *
          α * B.map (traceTransportValue t.val) * traceGauge (-transportShortEntry (E t)) := by
  intro W E M
  obtain ⟨P,B,p0,b0,pb,bp,dp,db,bnd,k,U,inv,right,ev⟩ :=
    transport_short_disk_normalized A hq hc hx hu hv f hf inj hp hπ
  refine ⟨P,B,p0,b0,pb,bp,dp,db,bnd,k,U,inv,right,?_⟩
  intro s t L C
  obtain ⟨lc,cl,ci,cd,pt,_,n,a,b,unit,ha,hb,bridge⟩ := ev s t
  refine ⟨lc,cl,ci,cd,?_⟩
  intro α Pi₀ event
  have uf : IsUnit ((k.matrix hv).map (traceTransportBall K).subtype) :=
    isUnit_of_mul_isUnit_right (show IsUnit (U * (k.matrix hv).map (traceTransportBall K).subtype)
      from by rw [inv]; exact isUnit_one)
  obtain ⟨comm,m,j,sq⟩ := transport_eventual_commute k hv (traceTransportBall K).subtype
    Pi₀ α (transportShortEntry (E s)) n a unit uf event
  have he := (transport_stable_eq k hv (traceTransportBall K).subtype U inv m n j a).trans ha
  have hb' : B.map (traceTransportValue s.val) * traceGauge (-transportShortEntry (E s)) * C =
      B.map (traceTransportValue t.val) * traceGauge (-transportShortEntry (E t)) := by
    rw [← ha,← hb,mul_assoc (U^n),mul_assoc (U^n),bridge,mul_assoc]
  have cu : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr (by rw [cd]; exact isUnit_one)
  exact transport_normalized_graph U _ C _ Pi₀ _ α _ m _ _ inv comm he sq hb' _ pt cu
#print axioms transport_short_eventual
end Q484.Crystal


