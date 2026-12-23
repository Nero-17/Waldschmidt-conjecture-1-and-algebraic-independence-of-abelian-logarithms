import N22ChosenDiskValues
import Q484.CrystalFull.TransportStable
import Q484.CrystalFull.JetModelHorizontalUnique
import Q484.CrystalFull.TransportOpenDisk
import Q484.Crystal.TraceTransportIntegralOrbit
import Q484.Crystal.TraceTransportRelatedMap

namespace Q484.Crystal
open Filter MvPowerSeries
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {R K σ : Type u} [CommRing R] [IsDomain R] [CharZero R] [NormedField K]
    [CompleteSpace K] [CharZero K] [IsUltrametricDist K] [Fintype σ]
    {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [Algebra ℤ_[p] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries σ R)}) (MvPowerSeries σ R)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]

theorem n22ChosenStableMatrix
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
      ∀ (t : σ → K) (ht : ∀ i, ‖t i‖ < 1),
        let E := A.map (traceIntegralEval f hf t ht)
        let W := A.map (traceIntegralConstant f hf)
        let orbit := fun n : ℕ => fun i => t i ^ (q^n)
        let G := frobeniusProduct (fun m => F.map (traceTransportValue (orbit m)))
        let valB := fun x : σ → K => B.map (traceTransportValue x)
        (∀ (n : ℕ) (l : TraceFrobRelated p (r*n) E W),
          let Rn := (l.matrix hv).map (traceTransportBall K).subtype
          Rn = D^n * valB t ∧ Rn = valB (orbit n) * G n) ∧
        ∀ᶠ n : ℕ in atTop, ∃ l : TraceFrobRelated p (r*n) E W,
          let Rn := (l.matrix hv).map (traceTransportBall K).subtype
          Rn = D^n * valB t ∧ Rn = valB (orbit n) * G n := by
  intro h F q M P h0 dP B D t ht E W orbit G valB
  obtain ⟨hD,_,_,bp,_,disk⟩ := n22ChosenDiskValues A hq hc hx hu hv f hf inj hp hπ P h0 dP
  obtain ⟨b,hb,htb⟩ := transport_open_radius p hp t ht
  obtain ⟨_,_,_,_,_,_,_,recover,_⟩ := disk ((p:ℝ)^(-b)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg hp (neg_lt_zero.mpr hb)) t htb
  obtain ⟨V,_,prod,P',B',hp0,_,pb',_,dp',_,_,ev⟩ :=
    transport_open_disk A hq hc hx hu hv f hf inj hp hπ
  have same : P' = P :=
    Q484.CrystalFull.jetModelHorizontalUnique M P' P (hp0.trans h0.symm) dp' dP
  have sameB : B' = B := by
    rw [same] at pb'
    calc
      B' = B * P * B' := by rw [bp,one_mul]
      _ = B := by rw [mul_assoc,pb',mul_one]
  obtain ⟨_,_,_,N,l₀,base⟩ := ev t ht
  rw [sameB] at base
  have nq : q ≠ 0 := by unfold q; omega
  let U := (q:K)⁻¹ • V
  have inv : U * D = 1 := by
    have coeffD : D = ((h.matrix hu).map constantCoeff).map f := by
      apply Matrix.ext
      intro i j
      rfl
    have e : V * D = (q:K) • 1 := by rw [coeffD]; exact prod
    unfold U
    rw [Matrix.smul_mul,e,smul_smul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr nq),one_smul]
  have eqU : U = D⁻¹ := by
    have right := Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp hD)
    calc
      U = U * (D * D⁻¹) := by rw [right,mul_one]
      _ = D⁻¹ := by rw [← mul_assoc,inv,one_mul]
  obtain ⟨k,hk⟩ := h.specialize hu (traceIntegralConstant f hf) hv W
    (congrArg (fun g : MvPowerSeries σ R →+* traceTransportBall K => A.map g)
      (trace_integral_constant_fixed (σ:=σ) f hf q nq))
  have keq : (k.matrix hv).map (traceTransportBall K).subtype = D := by
    rw [← hk]
    exact trace_integral_constant_matrix f hf (h.matrix hu)
  have ki : U * (k.matrix hv).map (traceTransportBall K).subtype = 1 := by rw [keq,inv]
  have cancel (n : ℕ) : D^n * U^n = 1 := by
    have du : D * U = 1 := mul_eq_one_comm.mp inv
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ D,pow_succ' U,mul_assoc,← mul_assoc D U,du,one_mul,ih]
  have unscale (n : ℕ) (Z : Matrix (Fin 2) (Fin 2) K)
      (hz : U^n * Z = valB t) : Z = D^n * valB t := by
    rw [← hz,← mul_assoc,cancel,one_mul]
  have identify (n : ℕ) (l : TraceFrobRelated p (r*n) E W) :
      (l.matrix hv).map (traceTransportBall K).subtype = D^n * valB t ∧
      (l.matrix hv).map (traceTransportBall K).subtype = valB (orbit n) * G n := by
    have fixed := unscale n _
      ((transport_stable_eq k hv (traceTransportBall K).subtype U ki n N l l₀).trans base)
    have moving : U^n * (valB (orbit n) * G n) = valB t := by
      rw [← mul_assoc,eqU]
      exact (recover n).2.2
    exact ⟨fixed,fixed.trans (unscale n _ moving).symm⟩
  refine ⟨identify,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨l,_⟩ := transport_stable_add k hv (traceTransportBall K).subtype U ki N m l₀
  exact ⟨l,identify (N+m) l⟩

#print axioms n22ChosenStableMatrix
end Q484.Crystal
