import Q484.HeightFull.ChartSlopeIndependent
namespace Q484.HeightGrid
open Q484.Height Q484.Mixed Q484.Signed Filter Topology NormedSpace
noncomputable section

variable {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]


omit [CharZero K] [CompleteSpace K] in
private theorem log_tail_pow (g : Kˣ →* Multiplicative K) {r : K} (hr : r ≠ 0) (m : ℕ)
    (hm : 0 < m) : bernardiUpperLog g (r^m) = (m : K) * bernardiUpperLog g r := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [pow_succ,bernardiUpperLog_mul g _ _ (pow_ne_zero _ hr) hr,ih,Nat.cast_succ,
      add_mul,one_mul]

theorem fibre_tail_identify (g : Kˣ →* Multiplicative K)
    (hg : NormalizedLog p (RingHom.id K) g)
    (S U : K → K) (q z chi r L : K)
    (hS : HasDerivAt S (chi * S q) q) (hq : S q ≠ 0)
    (hU : HasDerivAt U 0 0) (hu : U 0 = 1)
    (lim : Tendsto (fun n : ℕ =>
      (r ^ (p ^ n : ℕ) * (S ((p : K)^n * z + q) / (U ((p : K)^n * z) * S q)) - 1) /
      (p : K)^n) atTop (𝓝 L)) :
    L = bernardiUpperLog g r + chi*z := by
  have hn : ‖(p : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p,norm_algebraMap']
    exact Padic.norm_p_lt_one
  have nz (n : ℕ) : (p : K)^n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn
  let f := fun a : K => S (a*z+q) / (U (a*z)*S q)
  have hft : Tendsto (fun n : ℕ => f ((p : K)^n)) atTop (𝓝 1) := by
    have htz := ht.mul_const z
    rw [zero_mul] at htz
    have htzq := htz.add_const q
    rw [zero_add] at htzq
    have h := (hS.continuousAt.tendsto.comp htzq).div
      ((hU.continuousAt.tendsto.comp htz).mul_const (S q)) (by rw [hu,one_mul]; exact hq)
    rw [hu,one_mul,div_self hq] at h
    exact h
  have hrt : Tendsto (fun n : ℕ => r ^ (p^n : ℕ)) atTop (𝓝 1) := by
    have h := (((lim.mul ht).add_const 1).div hft one_ne_zero)
    rw [mul_zero,zero_add,div_one] at h
    refine h.congr' ?_
    filter_upwards [hft.eventually_ne one_ne_zero] with n hn'
    change ( (r ^ (p^n : ℕ) * f ((p:K)^n) - 1) / (p:K)^n * (p:K)^n + 1) /
        f ((p:K)^n) = _
    rw [div_mul_cancel₀ _ (nz n),sub_add_cancel,mul_div_cancel_right₀ _ hn']
  obtain ⟨k,hk,hkn⟩ := ((hrt.eventually (fibre_log_near_one p g hg)).and
    (hrt.eventually_ne one_ne_zero)).exists
  have hr : r ≠ 0 := by
    intro h
    apply hkn
    rw [h,zero_pow (pow_pos hp.out.pos k).ne']
  have h := regularized_fibre_limit p S U q ((p:K)^k*z) chi _ hS hq hU hu hk.2
  have h' : Tendsto (fun n : ℕ =>
      ((r ^ (p^k : ℕ)) ^ (p^n : ℕ) * (S ((p:K)^n * ((p:K)^k*z) + q) /
        (U ((p:K)^n * ((p:K)^k*z)) * S q)) - 1) / (p:K)^n)
        atTop (𝓝 (L * (p:K)^k)) := by
    refine ((lim.comp (tendsto_add_atTop_nat k)).mul_const ((p:K)^k)).congr'
      (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply,pow_add,← mul_assoc]
    rw [mul_comm (p^n : ℕ) (p^k),pow_mul r]
    field_simp [nz]
  rw [hk.1] at h
  have eq := tendsto_nhds_unique h' h
  rw [log_tail_pow g hr _ (pow_pos hp.out.pos _),Nat.cast_pow] at eq
  apply mul_right_cancel₀ (nz k)
  rw [eq]
  ring

end
end Q484.HeightGrid

namespace Q484.HeightGrid
open Q484.Height Q484.Mixed Q484.Signed Filter Topology
noncomputable section
variable {I K : Type} [LinearOrder I] [NontriviallyNormedField K] [CharZero K]
    [CompleteSpace K] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]

theorem marked_central_coordinate_tail (g : Kˣ →* Multiplicative K)
    (hg : NormalizedLog p (RingHom.id K) g) :
    ∀ (S U : K → K) (q chi s d : I → K) (D : PairIndex I → K)
    (e : PairIndex I) (n₀ : ℕ) (L : K) (y : ℕ → K),
    let H := fun a => s e.val.2 * S (a+q e.val.2) / (S a * S (q e.val.2))
    (∀ i, s i ≠ 0) → q e.val.1 ≠ 0 → S (q e.val.2) ≠ 0 →
    HasDerivAt S (chi e.val.2 * S (q e.val.2)) (q e.val.2) →
    HasDerivAt U 0 0 → U 0 = 1 → (∀ x, S x = x * U x) →
    y 1 = s e.val.2 * D e / (d e.val.1 * d e.val.2) →
    (∀ m : ℕ, 0 < m → H (m*q e.val.1) ≠ 0) →
    (∀ m : ℕ, 0 < m → y (m+1) = y m * y 1 * poincareCocycle H (m*q e.val.1) (q e.val.1)) →
    Tendsto (fun n : ℕ => ((p : K)^n*q e.val.1*y (p^n) / s e.val.2 - 1) / (p : K)^n)
      atTop (𝓝 L) →
    (n₀ : K) * L = chartArgument (fun j : PairIndex I => j.val.1) (fun j => j.val.2) n₀
      (cmReceivingFrame g S q chi s d D 0) (some (.inr e)) := by

  intro S U q chi s d D e n₀ L y H hs hz hq hS hU hu hσ hy nz step limit
  have hL : L = bernardiUpperLog g (y 1*S (q e.val.1)*S (q e.val.2)/
      (s e.val.2*S (q e.val.1+q e.val.2))) + chi e.val.2*q e.val.1 := by
    have eq : y 1*S (q e.val.1)*S (q e.val.2)/(s e.val.2*S (q e.val.1+q e.val.2)) =
        y 1 / H (q e.val.1) := by
      unfold H
      rw [div_div_eq_mul_div,mul_assoc (y 1)]
    rw [eq]
    apply fibre_tail_identify p g hg S U _ _ _ _ _ hS hq hU hu
    refine limit.congr' (Eventually.of_forall fun n => ?_)
    simp only [cocycle_ray H _ y nz step _ (pow_pos hp.out.pos n),Nat.cast_pow]
    unfold H
    rw [hσ ((p : K)^n*q e.val.1)]
    have hn : (p : K)^n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hse := hs e.val.2
    simp only [div_eq_mul_inv,mul_inv_rev]
    field_simp
  rw [hy] at hL
  rw [hL,← fibreArgument_frame g S q chi s d D n₀ hs]
  rfl

theorem marked_central_slope_tail (g : Kˣ →* Multiplicative K)
    (hg : NormalizedLog p (RingHom.id K) g) :
    ∀ (S U A X Y ζ : K → K) (B : AddSubgroup K) (q chi s d : I → K) (D : PairIndex I → K)
    (e : PairIndex I) (n₀ : ℕ) (L : K) (y : ℕ → K),
    let H := fun a => s e.val.2 * S (a+q e.val.2) / (S a * S (q e.val.2))
    let z := q e.val.1
    let r := q e.val.2
    SlopeDisc S A X Y ζ B → (∀ i, s i ≠ 0) → z/2 ∈ B → r ∈ B → S r ≠ 0 →
    chi e.val.2 = ζ r → HasDerivAt U 0 0 → U 0 = 1 → (∀ x, S x = x * U x) →
    y 1 = s e.val.2 * D e / (d e.val.1 * d e.val.2) →
    (∀ m : ℕ, 0 < m → S (m*z) ≠ 0 ∧ S (m*z+r) ≠ 0) →
    (∀ m : ℕ, 0 < m → GoodChord X Y (m*z) z ∧ GoodChord X Y (m*z+z) r) →
    (∀ m : ℕ, 0 < m → y (m+1) = y m * y 1 /
      (s e.val.2 * (-chordSlope X Y (m*z) z - chordSlope X Y (m*z+z) r))) →
    Tendsto (fun n : ℕ => ((p : K)^n*q e.val.1*y (p^n) / s e.val.2 - 1) / (p : K)^n)
      atTop (𝓝 L) →
    (n₀ : K) * L = chartArgument (fun j : PairIndex I => j.val.1) (fun j => j.val.2) n₀
      (cmReceivingFrame g S q chi s d D 0) (some (.inr e)) := by
  have main := marked_central_coordinate_tail (I := I) p g hg
  intro S U A X Y ζ B q chi s d D e n₀ L y H z r disc hs half hr sr hchi hU hu hσ hy nz good step limit
  have sz : S z ≠ 0 := by simpa using (nz 1 Nat.one_pos).1
  have szr : S (z+r) ≠ 0 := by simpa using (nz 1 Nat.one_pos).2
  have hz : z ≠ 0 := fun h => sz (h ▸ disc.zero)
  have mem : z ∈ B := by
    rw [show z = z/2+z/2 by ring]
    exact B.add_mem half half
  refine main S U q chi s d D e n₀ L y hs hz sr ?_ hU hu hσ hy ?_ ?_ limit
  · rw [hchi]
    exact disc.ds _ hr sr
  · intro m hm
    exact div_ne_zero (mul_ne_zero (hs _) (nz m hm).2) (mul_ne_zero (nz m hm).1 sr)
  · intro m hm
    have hh : (m:K)*(z/2) ∈ B := by
      simpa only [nsmul_eq_mul] using B.nsmul_mem half m
    have hmz : (m:K)*z ∈ B := by
      simpa only [nsmul_eq_mul] using B.nsmul_mem mem m
    have hv := nz (m+1) (Nat.succ_pos _)
    rw [Nat.cast_succ,add_mul,one_mul] at hv
    have eq := disc.cocycle hmz mem hr (by rw [add_div,mul_div_assoc]; exact B.add_mem hh half)
      (by rw [sub_div,mul_div_assoc]; exact B.sub_mem hh half) (hs e.val.2)
      (nz m hm).1 sz sr (nz m hm).2 szr hv.1 hv.2 (good m hm).1 (good m hm).2
    rw [step m hm,eq,mul_one_div]


theorem marked_central_independent_tail (g : Kˣ →* Multiplicative K)
    (hg : NormalizedLog p (RingHom.id K) g) :
    ∀ (S U A X Y ζ : K → K) (B : AddSubgroup K) (q chi s d : I → K) (D : PairIndex I → K)
    (e : PairIndex I) (n₀ : ℕ) (L : K) (y : ℕ → K),
    let H := fun a => s e.val.2 * S (a+q e.val.2) / (S a * S (q e.val.2))
    let z := q e.val.1
    let r := q e.val.2
    SlopeDisc S A X Y ζ B → (∀ i, s i ≠ 0) → z/2 ∈ B → r ∈ B →
    (LinearIndependent ℤ q ∨ LinearIndependent ℚ q) → (∀ x ∈ B, x ≠ 0 → S x ≠ 0) →
    chi e.val.2 = ζ r → HasDerivAt U 0 0 → U 0 = 1 → (∀ x, S x = x * U x) →
    y 1 = s e.val.2 * D e / (d e.val.1 * d e.val.2) →
    (∀ m : ℕ, 0 < m → y (m+1) = y m * y 1 /
      (s e.val.2 * (-chordSlope X Y (m*z) z - chordSlope X Y (m*z+z) r))) →
    Tendsto (fun n : ℕ => ((p : K)^n*q e.val.1*y (p^n) / s e.val.2 - 1) / (p : K)^n)
      atTop (𝓝 L) →
    (n₀ : K) * L = chartArgument (fun j : PairIndex I => j.val.1) (fun j => j.val.2) n₀
      (cmReceivingFrame g S q chi s d D 0) (some (.inr e)) := by
  have main := marked_central_slope_tail (I := I) p g hg
  intro S U A X Y ζ B q chi s d D e n₀ L y H z r disc hs half hr li unit hchi hU hu hσ hy step limit
  have nq (i : I) : q i ≠ 0 := li.elim (fun h => h.ne_zero i) (fun h => h.ne_zero i)
  have mem : z ∈ B := by
    rw [show z = z/2+z/2 by ring]
    exact B.add_mem half half
  have mm (m : ℕ) : (m:K)*z ∈ B := by
    simpa only [nsmul_eq_mul] using B.nsmul_mem mem m
  have nz (m : ℕ) (hm : 0 < m) : S (m*z) ≠ 0 ∧ S (m*z+r) ≠ 0 :=
    ⟨unit _ (mm m) (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (nq _)),
      unit _ (B.add_mem (mm m) hr) (independent_positive_sum li _ _ m hm)⟩
  have sr := unit _ hr (nq e.val.2)
  refine main S U A X Y ζ B q chi s d D e n₀ L y disc hs half hr sr hchi hU hu hσ
    hy nz ?_ step limit
  intro m hm
  have hv := nz (m+1) (Nat.succ_pos _)
  rw [Nat.cast_succ,add_mul,one_mul] at hv
  exact ⟨disc.good unit (mm m) mem (nz m hm).1 (unit _ mem (nq _)) hv.1,
    disc.good unit (B.add_mem (mm m) mem) hr hv.1 sr hv.2⟩


end
end Q484.HeightGrid
