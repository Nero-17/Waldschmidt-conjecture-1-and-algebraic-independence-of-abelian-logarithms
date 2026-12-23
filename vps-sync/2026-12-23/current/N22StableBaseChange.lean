import N22ChosenStableMatrix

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

variable {L : Type u} [NormedField L] [IsUltrametricDist L]
    [Algebra ℤ_[p] (traceTransportBall L)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall L)}) (traceTransportBall L)]

theorem n22StableBaseChange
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
      ∀ (t : σ → K) (ht : ∀ i, ‖t i‖ < 1),
        let E := A.map (traceIntegralEval f hf t ht)
        let W := A.map (traceIntegralConstant f hf)
        let Bt := B.map (traceTransportValue t)
        (∀ᶠ n : ℕ in atTop, TraceFrobRelated p ((r*d)*n) (E.map g) (W.map g)) ∧
        ∀ (n : ℕ) (a : TraceFrobRelated p ((r*d)*n) (E.map g) (W.map g)),
          (((D.map j)^d)⁻¹)^n * (a.matrix hvL).map (traceTransportBall L).subtype = Bt.map j := by
  intro h F q M P h0 dP B D t ht E W Bt
  have hD : IsUnit D := (n22ChosenDiskValues A hq hc hx hu hv f hf inj hp hπ P h0 dP).1
  obtain ⟨_,event⟩ := n22ChosenStableMatrix A hq hc hx hu hv f hf inj hp hπ P h0 dP t ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 event
  constructor
  · filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨l,_⟩ := hN (d*n) (hn.trans (Nat.le_mul_of_pos_left n hd))
    rw [Nat.mul_assoc]
    exact l.map g
  have nq : q ≠ 0 := by unfold q; omega
  obtain ⟨k,hk⟩ := h.specialize hu (traceIntegralConstant f hf) hv W
    (congrArg (fun g : MvPowerSeries σ R →+* traceTransportBall K => A.map g)
      (trace_integral_constant_fixed (σ:=σ) f hf q nq))
  have keq : (k.matrix hv).map (traceTransportBall K).subtype = D := by
    rw [← hk]
    exact trace_integral_constant_matrix f hf (h.matrix hu)
  obtain ⟨l,hl,_⟩ := hN N le_rfl
  change (l.matrix hv).map (traceTransportBall K).subtype = D^N * Bt at hl
  let Φ : Matrix (Fin 2) (Fin 2) K →+* Matrix (Fin 2) (Fin 2) L := j.mapMatrix
  have transport (Z : Matrix (Fin 2) (Fin 2) (traceTransportBall K)) :
      (Z.map g).map (traceTransportBall L).subtype = Φ (Z.map (traceTransportBall K).subtype) := by
    apply Matrix.ext
    intro i a
    exact comm (Z i a)
  have he : ((k.map g).matrix hvL).map (traceTransportBall L).subtype = Φ D := by
    rw [← k.matrix_map hv g hvL,transport,keq]
  have hbase : ((l.map g).matrix hvL).map (traceTransportBall L).subtype = (Φ D)^N * Φ Bt := by
    rw [← l.matrix_map hv g hvL,transport,hl,map_mul,map_pow]
  let U := (Φ D)⁻¹
  have inv : U * Φ D = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hD.map Φ))
  have ki : U * ((k.map g).matrix hvL).map (traceTransportBall L).subtype = 1 := by
    rw [he,inv]
  have cancel (m : ℕ) : U^m * (Φ D)^m = 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ U,pow_succ' (Φ D),mul_assoc,← mul_assoc U (Φ D),inv,one_mul,ih]
  have stable (m : ℕ) (a : TraceFrobRelated p (r*m) (E.map g) (W.map g)) :
      U^m * (a.matrix hvL).map (traceTransportBall L).subtype = Φ Bt := by
    rw [transport_stable_eq (k.map g) hvL (traceTransportBall L).subtype U ki m N a (l.map g),
      hbase,← mul_assoc,cancel,one_mul]
  intro n
  rw [Nat.mul_assoc]
  intro a
  have powinv : ((D.map j)^d)⁻¹ = U^d := Matrix.inv_eq_left_inv (cancel d)
  rw [powinv,← pow_mul]
  exact stable (d*n) a

#print axioms n22StableBaseChange
end Q484.Crystal
