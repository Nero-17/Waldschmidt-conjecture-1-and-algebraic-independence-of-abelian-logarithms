import N22StableBaseChange
import Q484.CrystalFull.TransportCrystalCompare
import Q484.Crystal.TraceTransportDetValue

namespace Q484.Crystal
open Filter MvPowerSeries Q484.CrystalFull
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {R K σ : Type} [CommRing R] [IsDomain R] [CharZero R] [NormedField K]
    [CompleteSpace K] [CharZero K] [IsUltrametricDist K] [Fintype σ]
    {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [Algebra ℤ_[p] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries σ R)}) (MvPowerSeries σ R)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]

variable {L : Type} [NormedField L] [CompleteSpace L] [CharZero L] [IsUltrametricDist L]
    [Algebra ℤ_[p] (traceTransportBall L)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall L)}) (traceTransportBall L)]

theorem n22ChosenShortCompareBaseChange
    (g : traceTransportBall K →+* traceTransportBall L) (j : K →+* L)
    (comm : ∀ x : traceTransportBall K,
      (traceTransportBall L).subtype (g x) = j ((traceTransportBall K).subtype x))
    (hvL : ¬ IsUnit (p:traceTransportBall L)) (d : ℕ) (hd : 0 < d)
    (A : WeierstrassCurve.Affine (MvPowerSeries σ R)) [A.IsElliptic]
    (hq : 1 < p^r) (hc : ∀ x : R, x^(p^r)-x ∈ Ideal.span {(p:R)})
    (hx : ¬ IsUnit (p:R))
    (hu : ¬ IsUnit (p:MvPowerSeries σ R)) (hv : ¬ IsUnit (p:traceTransportBall K))
    (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hp : 1 < (p:ℝ)) (hπ : ‖(p:K)‖ = 1/(p:ℝ)) :
    let h := trace_transport_power_related A r hq hc
    let F := (h.matrix hu).map (MvPowerSeries.map f)
    let q := p^r
    let M := fun i : σ => (traceCompleteConnection A hu
      ((pderiv i : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)).restrictScalars ℤ_[p])).map
        (MvPowerSeries.map f)
    ∀ P : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K),
      P.map constantCoeff = 1 → (∀ i, P.map (pderiv i) = M i * P) →
      let B := P.adjugate
      let D := F.map constantCoeff
      ∀ (s t : σ → K) (hs : ∀ i, ‖s i‖ < 1) (ht : ∀ i, ‖t i‖ < 1),
        let E := A.map (traceIntegralEval f hf s hs)
        let T := A.map (traceIntegralEval f hf t ht)
        let W := A.map (traceIntegralConstant f hf)
        let Ps := P.map (traceTransportValue s)
        let Pt := P.map (traceTransportValue t)
        let Bs := B.map (traceTransportValue s)
        let Bt := B.map (traceTransportValue t)
        let G := traceGauge (transportShortEntry E)
        let H := traceGauge (transportShortEntry T)
        let C₀ := G * Ps * Bt * H⁻¹
        ∀ Z : Matrix (Fin 2) (Fin 2) K, Z = H * Pt * Bs * G⁻¹ →
          C₀.det = 1 ∧ C₀ = Z⁻¹ ∧
          ∀ C, CrystalShortCompare p (r*d) (E.map g) (T.map g) (W.map g) C ↔ C = C₀.map j := by
  -- N22 → U15/N24: instantiate E,T with the actual models and discharge
  -- the forward Z equation by path substitution. No tangent or height claim here.
  intro h F q M P h0 dP B D s t hs ht E T W Ps Pt Bs Bt G H C₀ Z hz
  obtain ⟨hD,det,_,_,_,disk⟩ := n22ChosenDiskValues A hq hc hx hu hv f hf inj hp hπ P h0 dP
  have values (x : σ → K) (hx' : ∀ i, ‖x i‖ < 1) :
      let X := P.map (traceTransportValue x)
      let Y := B.map (traceTransportValue x)
      X * Y = 1 ∧ Y * X = 1 ∧ X.det = 1 ∧ Y.det = 1 := by
    intro X Y
    obtain ⟨b,hb,hxb⟩ := transport_open_radius p hp x hx'
    obtain ⟨sum,xy,yx,_⟩ := disk ((p:ℝ)^(-b)) (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg hp (neg_lt_zero.mpr hb)) x hxb
    have dx : X.det = 1 := trace_transport_det_value P x (fun i k => (sum i k).1.summable) det
    refine ⟨xy,yx,dx,?_⟩
    change X * Y = 1 at xy
    have e := congrArg Matrix.det xy
    rwa [Matrix.det_mul,dx,one_mul,Matrix.det_one] at e
  obtain ⟨ps,bs,ds,_⟩ := values s hs
  obtain ⟨pt,bt,_,dt⟩ := values t ht
  change Ps * Bs = 1 at ps
  change Bs * Ps = 1 at bs
  change Bt * Pt = 1 at bt
  change Ps.det = 1 at ds
  change Bt.det = 1 at dt
  have gi : G⁻¹ * G = 1 := by unfold G; rw [trace_gauge_inv,trace_gauge_neg_mul]
  have ig : G * G⁻¹ = 1 := by unfold G; rw [trace_gauge_inv,trace_gauge_mul_neg]
  have hi : H⁻¹ * H = 1 := by unfold H; rw [trace_gauge_inv,trace_gauge_neg_mul]
  have short : Bs * G⁻¹ * C₀ = Bt * H⁻¹ := by
    unfold C₀
    simp only [← mul_assoc]
    rw [mul_assoc Bs G⁻¹ G,gi,mul_one,bs,one_mul]
  refine ⟨?_,?_,?_⟩
  · unfold C₀ G H
    simp only [trace_gauge_inv,Matrix.det_mul,trace_gauge_det,ds,dt,one_mul]
  · symm
    apply Matrix.inv_eq_left_inv
    rw [hz]
    unfold C₀
    simp only [← mul_assoc]
    rw [mul_assoc _ H⁻¹ H,hi,mul_one,mul_assoc _ Bt Pt,bt,mul_one,
      mul_assoc _ Ps Bs,ps,mul_one,ig]
  let Φ : Matrix (Fin 2) (Fin 2) K →+* Matrix (Fin 2) (Fin 2) L := j.mapMatrix
  have gauge (Y : WeierstrassCurve (traceTransportBall K)) :
      traceGauge (-transportShortEntry (Y.map g)) = Φ ((traceGauge (transportShortEntry Y))⁻¹) := by
    rw [trace_gauge_inv]
    have hY : transportShortEntry (Y.map g) = j (transportShortEntry Y) := by
      change -(((traceTransportBall L).subtype (g Y.a₁))^2 +
        4*(traceTransportBall L).subtype (g Y.a₂))/12 = j (transportShortEntry Y)
      rw [comm,comm]
      have four : j (4 : K) = 4 := by simpa only [Nat.cast_ofNat] using map_natCast j 4
      have twelve : j (12 : K) = 12 := by simpa only [Nat.cast_ofNat] using map_natCast j 12
      simp [transportShortEntry,four,twelve]
    rw [hY]
    change _ = (traceGauge (-transportShortEntry Y)).map j
    ext i k
    fin_cases i <;> fin_cases k <;> simp [traceGauge]
  have stable := n22StableBaseChange g j comm hvL d hd A hq hc hx hu hv f hf inj hp hπ P h0 dP
  obtain ⟨es,ns⟩ := stable s hs
  obtain ⟨et,nt⟩ := stable t ht
  let U := ((Φ D)^d)⁻¹
  have uu : IsUnit U := by
    have u := (Matrix.isUnit_iff_isUnit_det _).mp ((hD.map Φ).pow d)
    exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_left_inverse (Matrix.mul_nonsing_inv _ u))
  have ub : IsUnit (Bs * G⁻¹) :=
    (show IsUnit Bs from ⟨⟨Bs,Ps,bs,ps⟩,rfl⟩).mul ⟨⟨G⁻¹,G,gi,ig⟩,rfl⟩
  intro C
  have test (n : ℕ) (a : TraceFrobRelated p ((r*d)*n) (E.map g) (W.map g))
      (b : TraceFrobRelated p ((r*d)*n) (T.map g) (W.map g)) :
      (a.matrix hvL).map (traceTransportBall L).subtype * traceGauge (-transportShortEntry (E.map g)) * C =
      (b.matrix hvL).map (traceTransportBall L).subtype * traceGauge (-transportShortEntry (T.map g))
      ↔ C = Φ C₀ := by
    have sa : U^n * (a.matrix hvL).map (traceTransportBall L).subtype = Φ Bs := ns n a
    have tb : U^n * (b.matrix hvL).map (traceTransportBall L).subtype = Φ Bt := nt n b
    have ge : traceGauge (-transportShortEntry (E.map g)) = Φ (G⁻¹) := gauge E
    have gt : traceGauge (-transportShortEntry (T.map g)) = Φ (H⁻¹) := gauge T
    rw [ge,gt,← (uu.pow n).mul_right_inj,← mul_assoc,← mul_assoc,← mul_assoc,sa,tb,
      ← map_mul,← map_mul,← short,map_mul Φ (Bs * G⁻¹) C₀,(ub.map Φ).mul_right_inj]
  constructor
  · intro hc'
    obtain ⟨n,⟨a,b⟩,X,Y,hX,hY,e⟩ := ((es.and et).and hc').exists
    rw [(crystalFrobPullback_iff a hvL X).mp hX,(crystalFrobPullback_iff b hvL Y).mp hY] at e
    exact (test n a b).mp e
  · intro eq
    filter_upwards [es,et] with n a b
    exact ⟨a.matrix hvL,b.matrix hvL,(crystalFrobPullback_iff a hvL _).mpr rfl,
      (crystalFrobPullback_iff b hvL _).mpr rfl,(test n a b).mpr eq⟩

#print axioms n22ChosenShortCompareBaseChange
end Q484.Crystal
