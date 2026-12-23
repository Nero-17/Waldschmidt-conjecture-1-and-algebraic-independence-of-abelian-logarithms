import N22ChosenHorizontalRecurrence
import Q484.Crystal.TraceTransportBounds
import Q484.Crystal.TraceTransportIterates
import Q484.Crystal.TraceTransportConstantV
import Q484.CrystalFull.TransportReferenceDet

namespace Q484.Crystal
open MvPowerSeries
universe u
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private theorem n22Recover {K : Type u} [Field K]
    (D G P B E J : Matrix (Fin 2) (Fin 2) K) (n : ℕ)
    (hd : IsUnit D) (pb : P * B = 1) (bp : B * P = 1)
    (ej : E * J = 1) (je : J * E = 1) (fac : G = E * D^n * B) :
    IsUnit G ∧ G⁻¹ * E * D^n = P ∧ (D⁻¹)^n * J * G = B := by
  have hE : IsUnit E := ⟨⟨E,J,ej,je⟩,rfl⟩
  have hB : IsUnit B := ⟨⟨B,P,bp,pb⟩,rfl⟩
  have hg : IsUnit G := by rw [fac]; exact (hE.mul (hd.pow n)).mul hB
  have move : G * P = E * D^n := by rw [fac,mul_assoc _ B P,bp,mul_one]
  have back : J * G = D^n * B := by rw [fac,← mul_assoc,← mul_assoc,je,one_mul]
  have cancel (m : ℕ) : (D⁻¹)^m * D^m = 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ D⁻¹, pow_succ' D, mul_assoc, ← mul_assoc D⁻¹ D,
        Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).mp hd), one_mul, ih]
  refine ⟨hg,?_,?_⟩
  · rw [mul_assoc,← move,← mul_assoc,
      Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det G).mp hg),one_mul]
  · rw [mul_assoc,back,← mul_assoc,cancel,one_mul]

variable {R K σ : Type u} [CommRing R] [IsDomain R] [CharZero R] [NormedField K]
    [CompleteSpace K] [CharZero K] [IsUltrametricDist K] [Fintype σ]
    {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [Algebra ℤ_[p] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries σ R)}) (MvPowerSeries σ R)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]

/-- Open-polydisk values for the given horizontal matrix. Both recovery
formulas use the same ordered product at every depth, including zero. -/
theorem n22ChosenDiskValues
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
      IsUnit D ∧ P.det = 1 ∧ P * B = 1 ∧ B * P = 1 ∧
      (∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 ((q:ℝ)*d.degree) ∧
        ‖coeff d (B i j)‖ ≤ max 1 ((q:ℝ)*d.degree)) ∧
      ∀ (ρ : ℝ), 0 ≤ ρ → ρ < 1 → ∀ t : σ → K, (∀ i, ‖t i‖ ≤ ρ) →
        let v := fun i => t i ^ q
        let U := fun m : ℕ => fun i => t i ^ (q^m)
        let G := frobeniusProduct (fun m => F.map (traceTransportValue (U m)))
        let pv := fun x : σ → K => P.map (traceTransportValue x)
        let bv := fun x : σ → K => B.map (traceTransportValue x)
        (∀ i j, HasSum (traceTransportTerm t (P i j)) (pv t i j) ∧
          HasSum (traceTransportTerm t (B i j)) (bv t i j) ∧
          HasSum (traceTransportTerm v (P i j)) (pv v i j) ∧
          HasSum (traceTransportTerm v (B i j)) (bv v i j)) ∧
        pv t * bv t = 1 ∧ bv t * pv t = 1 ∧ pv v * bv v = 1 ∧ bv v * pv v = 1 ∧
        F.map (traceTransportValue t) * pv t = pv v * D ∧
        bv v * F.map (traceTransportValue t) = D * bv t ∧
        (∀ n, IsUnit (G n) ∧ (G n)⁻¹ * pv (U n) * D^n = pv t ∧
          (D⁻¹)^n * bv (U n) * G n = bv t) ∧
        ∀ n m, (G n)⁻¹ * pv (U n) * D^n = (G m)⁻¹ * pv (U m) * D^m ∧
          (D⁻¹)^n * bv (U n) * G n = (D⁻¹)^m * bv (U m) * G m := by
  intro h F q M P h0 dP B D
  have nq : q ≠ 0 := by unfold q; omega
  have det : P.det = 1 := trace_transport_det_mv M P dP h0
    (trace_transport_power_system A hu r hq f inj hc).1
  have pb : P * B = 1 := by unfold B; rw [Matrix.mul_adjugate,det,one_smul]
  have bp : B * P = 1 := by unfold B; rw [Matrix.adjugate_mul,det,one_smul]
  have recP : F * P = P.map (expand (σ:=σ) (R:=K) q nq) * D.map C :=
    n22ChosenHorizontalRecurrence A hq hc hx hu hv f hf inj hp hπ P h0 dP
  let D₀ := (h.matrix hu).map constantCoeff
  have hd₀ : D₀.det = (q:R) := transport_reference_det A hq hc hu hx
  obtain ⟨V,hV,hprod⟩ := trace_transport_constant_v_dvd D₀ q (dvd_of_eq hd₀) f hf
  have coeffD : D = D₀.map f := by
    apply Matrix.ext
    intro i j
    rfl
  have prod : V * D = (q:K) • 1 := by rw [coeffD]; exact hprod
  have inv : ((q:K)⁻¹ • V) * D = 1 := by
    rw [Matrix.smul_mul,prod,smul_smul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr nq),one_smul]
  have unitD : IsUnit D := ⟨⟨D,(q:K)⁻¹ • V,mul_eq_one_comm.mp inv,inv⟩,rfl⟩
  have bound : ‖(q:K)⁻¹‖ ≤ (q:ℝ) := by
    unfold q
    rw [norm_inv,Nat.cast_pow,Nat.cast_pow,norm_pow,hπ,one_div,inv_pow,inv_inv]
  have integral : ∀ i j d, ‖coeff d (F i j)‖ ≤ 1 := by
    intro i j d
    unfold F
    rw [Matrix.map_apply,coeff_map]
    exact hf _
  have bounds (i j : Fin 2) (d : σ →₀ ℕ) :
      ‖coeff d (P i j)‖ ≤ max 1 ((q:ℝ)*d.degree) ∧
      ‖coeff d (B i j)‖ ≤ max 1 ((q:ℝ)*d.degree) :=
    trace_transport_bounds q hq (expand (σ:=σ) (R:=K) q nq).toRingHom
      (trace_transport_coeff q nq) P F V prod hV bound integral det h0 recP d i j
  refine ⟨unitD,det,pb,bp,bounds,?_⟩
  intro ρ _ hρ t ht v U G pv bv
  have hvq (i : σ) : ‖v i‖ ≤ ρ := by
    unfold v
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) ((ht i).trans hρ.le) nq).trans (ht i)
  have eval := trace_transport_evaluate q hq P B F pb bp recP integral bounds
  obtain ⟨pt,bt,forward⟩ := eval t ρ hρ ht
  obtain ⟨pq,bq,_⟩ := eval v ρ hρ hvq
  change pv t * bv t = 1 at pt
  change bv t * pv t = 1 at bt
  change pv v * bv v = 1 at pq
  change bv v * pv v = 1 at bq
  change F.map (traceTransportValue t) * pv t = pv v * D at forward
  have reverse : bv v * F.map (traceTransportValue t) = D * bv t := by
    calc
      _ = bv v * ((F.map (traceTransportValue t) * pv t) * bv t) := by
        rw [mul_assoc (F.map (traceTransportValue t)),pt,mul_one]
      _ = D * bv t := by rw [forward,← mul_assoc,← mul_assoc,bq,one_mul]
  have recover (n : ℕ) : IsUnit (G n) ∧ (G n)⁻¹ * pv (U n) * D^n = pv t ∧
      (D⁻¹)^n * bv (U n) * G n = bv t := by
    have hn (i : σ) : ‖U n i‖ ≤ ρ := by
      unfold U
      rw [norm_pow]
      exact (pow_le_of_le_one (norm_nonneg _) ((ht i).trans hρ.le)
        (pow_ne_zero n nq)).trans (ht i)
    obtain ⟨pn,bn,_⟩ := eval (U n) ρ hρ hn
    exact n22Recover D (G n) (pv t) (bv t) (pv (U n)) (bv (U n)) n unitD pt bt pn bn
      (trace_transport_at_iterates q hq P B F pb bp recP integral bounds t ρ hρ ht n)
  refine ⟨?_,pt,bt,pq,bq,forward,reverse,recover,?_⟩
  · intro i j
    exact ⟨(trace_transport_summable q (P i j) (fun d => (bounds i j d).1) t ρ hρ ht).hasSum,
      (trace_transport_summable q (B i j) (fun d => (bounds i j d).2) t ρ hρ ht).hasSum,
      (trace_transport_summable q (P i j) (fun d => (bounds i j d).1) v ρ hρ hvq).hasSum,
      (trace_transport_summable q (B i j) (fun d => (bounds i j d).2) v ρ hρ hvq).hasSum⟩
  · intro n m
    exact ⟨(recover n).2.1.trans (recover m).2.1.symm,
      (recover n).2.2.trans (recover m).2.2.symm⟩

#print axioms n22ChosenDiskValues
end Q484.Crystal
