import Q484.HeightFull.LongDiskVector
namespace Q484.HeightDisk
open PowerSeries Filter Topology
open scoped Classical
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 700000

theorem vectorDiskHom {G U : Type} [AddCommGroup G] [AddCommGroup U]
    {p : ℕ} (H : AddSubgroup G) (e : parameterDisk p K ≃+ H) (π : U →+ G)
    (b : U → K) (ζ : parameterDisk p K → K) (slope : G → G → K)
    (law : ∀ P Q, b (P+Q) = b P + b Q - slope (π P) (π Q))
    (zlaw : ∀ u v, ζ (u+v) = ζ u + ζ v + slope (e u).val (e v).val) :
    ∃ f : H.comap π →+ K, ∀ (P : H.comap π) (r : parameterDisk p K),
      π P.val = (e r).val → f P = b P.val + ζ r := by
  let t : H.comap π → parameterDisk p K := fun P => e.symm ⟨π P.val,P.property⟩
  have he (P : H.comap π) : (e (t P)).val = π P.val := congrArg Subtype.val (e.apply_symm_apply _)
  have add (P Q : H.comap π) : t (P+Q) = t P + t Q := by
    apply e.injective
    apply Subtype.ext
    rw [map_add,AddSubgroup.coe_add,he,he,he,AddSubgroup.coe_add,map_add]
  let w := fun P : H.comap π => b P.val + ζ (t P)
  have hw (P Q : H.comap π) : w (P+Q) = w P + w Q := by
    unfold w
    rw [AddSubgroup.coe_add,law,add,zlaw,he,he]
    ring
  refine ⟨⟨⟨w,?_⟩,hw⟩,?_⟩
  · have h := hw 0 0
    rw [zero_add] at h
    exact (add_left_cancel ((add_zero (w 0)).trans h)).symm
  · intro P r hr
    have h : t P = r := e.injective (Subtype.ext ((he P).trans hr))
    change w P = _
    unfold w
    rw [h]

theorem vectorDiskMult {G U : Type} [AddCommGroup G] [AddCommGroup U]
    {p : ℕ} (H : AddSubgroup G) (e : parameterDisk p K ≃+ H) (π : U →+ G)
    (b : U → K) (ζ : parameterDisk p K → K)
    (f : H.comap π →+ K)
    (hf : ∀ (P : H.comap π) (r : parameterDisk p K), π P.val = (e r).val → f P = b P.val + ζ r)
    (P : U) (r : parameterDisk p K) (hr : π P = (e r).val) (n : ℕ) :
    b (n • P) + ζ (n • r) = (n:K) * (b P + ζ r) := by
  let Q : H.comap π := ⟨P,show π P ∈ H by rw [hr]; exact (e r).property⟩
  have he : π (n • P) = (e (n • r)).val := by rw [map_nsmul,map_nsmul,AddSubgroup.coe_nsmul,hr]
  have hm := hf (n • Q) (n • r) he
  rw [map_nsmul,nsmul_eq_mul,hf Q r hr] at hm
  exact hm.symm
#print axioms vectorDiskMult
theorem vectorDiskShrink {G U I : Type} [AddCommGroup G] [AddCommGroup U] [Finite I]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (H : AddSubgroup G) (e : parameterDisk p K ≃+ H) (π : U →+ G)
    (b : U → K) (ζ : parameterDisk p K → K)
    (f : H.comap π →+ K)
    (hf : ∀ (P : H.comap π) (r : parameterDisk p K), π P.val = (e r).val → f P = b P.val + ζ r)
    (P : I → U) (r : I → parameterDisk p K) (hr : ∀ i, π (P i) = (e (r i)).val) :
    ∀ᶠ n : ℕ in atTop, ∀ i,
      π (p^n • P i) = (e (p^n • r i)).val ∧
      ‖b (p^n • P i) + ζ (p^n • r i)‖ ≤ ((p:ℝ)^6)⁻¹ := by
  apply eventually_all.mpr
  intro i
  let Q : H.comap π := ⟨P i,show π (P i) ∈ H by rw [hr]; exact (e (r i)).property⟩
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hn : ‖(p:K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p,norm_algebraMap']
    exact Padic.norm_p_lt_one
  have ht : Tendsto (fun n : ℕ => (p:K)^n * f Q) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn).mul_const (f Q)
  filter_upwards [ht.norm.eventually (gt_mem_nhds (show ‖(0:K)‖ < ((p:ℝ)^6)⁻¹ by
    rw [norm_zero]; positivity))] with n h
  have he : π (p^n • P i) = (e (p^n • r i)).val := by rw [map_nsmul,map_nsmul,AddSubgroup.coe_nsmul,hr]
  refine ⟨he,?_⟩
  have hm := hf (p^n • Q) (p^n • r i) he
  rw [map_nsmul,nsmul_eq_mul,Nat.cast_pow] at hm
  change ‖(p:K)^n * f Q‖ < ((p:ℝ)^6)⁻¹ at h
  rw [hm] at h
  exact h.le

theorem longDiskHom {G : Type} [AddCommGroup G]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) [E.IsElliptic] (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (H : AddSubgroup E.toAffine.Point) (e : parameterDisk p K ≃+ H)
    (he : ∀ q : parameterDisk p K, (e q).val = longGroupPoint E W T q.val)
    (π : G →+ E.toAffine.Point) (b : G → K)
    (law : ∀ P Q, b (P+Q) = b P + b Q - longDiskSlope E (π P) (π Q)) :
    ∃ f : H.comap π →+ K, ∀ (P : H.comap π) (r : parameterDisk p K),
      π P.val = (e r).val → f P = b P.val + longL E W T r.val := by
  have hz := (longDiskZeta E W T hw hflow H e he
    (zetaLaw p E W T h1 h2 h3 h4 h6 hw hflow)).2
  exact vectorDiskHom H e π b (fun z => longL E W T z.val) (longDiskSlope E) law hz
#print axioms longDiskHom
#print axioms vectorDiskShrink
end Q484.HeightDisk



