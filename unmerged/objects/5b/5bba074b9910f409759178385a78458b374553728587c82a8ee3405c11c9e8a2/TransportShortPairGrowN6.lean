import Q484.CrystalFull.TransportShortNormalized
namespace Q484.Crystal
open Filter
section
variable {R K : Type*} [CommRing R] [Field K] {p r : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]

def ShortGrowEventN6 (hv : ¬ IsUnit (p:R)) (ι : R →+* K)
    (A B W : WeierstrassCurve.Affine R) [A.IsElliptic] [B.IsElliptic] [W.IsElliptic]
    (a b : K) (S : Matrix (Fin 2) (Fin 2) K) (r : ℕ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ (l : TraceFrobRelated p (r*m) A W) (j : TraceFrobRelated p (r*m) B W),
    IsUnit ((l.matrix hv).map ι) ∧
    (l.matrix hv).map ι * traceGauge (-a) * S⁻¹ = (j.matrix hv).map ι * traceGauge (-b)

variable {A B C D W Z : WeierstrassCurve.Affine R}
    [A.IsElliptic] [B.IsElliptic] [C.IsElliptic] [D.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
    {hv : ¬ IsUnit (p:R)} {ι : R →+* K} {a b c d : K} {S T : Matrix (Fin 2) (Fin 2) K}

theorem transport_short_growN6 (k : TraceFrobRelated p r W W)
    (hk : IsUnit ((k.matrix hv).map ι)) (n : ℕ)
    (l : TraceFrobRelated p (r*n) A W) (j : TraceFrobRelated p (r*n) B W)
    (hl : IsUnit ((l.matrix hv).map ι))
    (eq : (l.matrix hv).map ι * traceGauge (-a) * S⁻¹ = (j.matrix hv).map ι * traceGauge (-b)) :
    ShortGrowEventN6 hv ι A B W a b S r := by
  filter_upwards [eventually_ge_atTop n] with m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨l,j,hl,eq⟩
  | succ m _ ih =>
    obtain ⟨x,y,hx,e⟩ := ih
    have x' : TraceFrobRelated p (r*(m+1)) A W := by rw [Nat.mul_succ]; exact x.trans k
    have y' : TraceFrobRelated p (r*(m+1)) B W := by rw [Nat.mul_succ]; exact y.trans k
    refine ⟨x',y',?_,?_⟩
    · rw [x.compose k x' hv (Nat.mul_succ r m),Matrix.map_mul]
      exact hk.mul hx
    · rw [x.compose k x' hv (Nat.mul_succ r m),y.compose k y' hv (Nat.mul_succ r m),
        Matrix.map_mul,Matrix.map_mul]
      simpa only [mul_assoc] using congrArg (fun M => (k.matrix hv).map ι * M) e

theorem transport_short_pair_growN6
    (h₁ : ShortGrowEventN6 hv ι A B W a b S r)
    (h₂ : ShortGrowEventN6 hv ι C D Z c d T r) :
    ∀ᶠ m : ℕ in atTop, ∃ (l : TraceFrobRelated p (r*m) A W) (j : TraceFrobRelated p (r*m) B W)
      (k : TraceFrobRelated p (r*m) C Z) (t : TraceFrobRelated p (r*m) D Z),
      IsUnit ((l.matrix hv).map ι) ∧ IsUnit ((k.matrix hv).map ι) ∧
      (l.matrix hv).map ι * traceGauge (-a) * S⁻¹ = (j.matrix hv).map ι * traceGauge (-b) ∧
      (k.matrix hv).map ι * traceGauge (-c) * T⁻¹ = (t.matrix hv).map ι * traceGauge (-d) := by
  filter_upwards [h₁,h₂] with m h g
  obtain ⟨l,j,hl,el⟩ := h
  obtain ⟨k,t,hk,ek⟩ := g
  exact ⟨l,j,k,t,hl,hk,el,ek⟩
end
open MvPowerSeries
universe u
variable {R K σ : Type u} [CommRing R] [IsDomain R] [CharZero R] [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] [Fintype σ]
    {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [Algebra ℤ_[p] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries σ R)}) (MvPowerSeries σ R)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 5500000

theorem transport_short_disk_growN6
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
      ∀ s t : {x : σ → K // ∀ i, ‖x i‖ < 1},
      let L := traceGauge (transportShortEntry (E t)) * P.map (traceTransportValue t.val) *
        B.map (traceTransportValue s.val) * traceGauge (-transportShortEntry (E s))
      let C := traceGauge (transportShortEntry (E s)) * P.map (traceTransportValue s.val) *
        B.map (traceTransportValue t.val) * traceGauge (-transportShortEntry (E t))
      L * C = 1 ∧ C * L = 1 ∧ C = L⁻¹ ∧ C.det = 1 ∧
      ShortGrowEventN6 hv (traceTransportBall K).subtype (E s) (E t) W
        (transportShortEntry (E s)) (transportShortEntry (E t)) L r := by
  intro W E M
  obtain ⟨P,B,p0,b0,pb,bp,dp,db,bnd,k,U,inv,_,ev⟩ :=
    transport_short_disk_normalized A hq hc hx hu hv f hf inj hp hπ
  refine ⟨P,B,p0,b0,pb,bp,dp,db,bnd,?_⟩
  intro s t L C
  obtain ⟨lc,cl,ci,cd,_,_,n,x,y,hx',_,_,e⟩ := ev s t
  refine ⟨lc,cl,ci,cd,?_⟩
  have hk : IsUnit ((k.matrix hv).map (traceTransportBall K).subtype) :=
    isUnit_of_mul_isUnit_right (show IsUnit (U * (k.matrix hv).map (traceTransportBall K).subtype)
      from by rw [inv]; exact isUnit_one)
  apply transport_short_growN6 k hk n x y hx'
  rw [← ci]
  exact e

#print axioms transport_short_disk_growN6
#print axioms transport_short_pair_growN6
end Q484.Crystal
