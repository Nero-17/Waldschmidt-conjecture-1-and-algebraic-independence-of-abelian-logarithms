import Q484.HeightFull.ChartPowerUnique

namespace Q484.HeightGrid
open Q484.Height Q484.Mixed Q484.Signed Filter Topology NormedSpace
noncomputable section
variable {I K : Type} [LinearOrder I] [NontriviallyNormedField K] [CharZero K]
    [CompleteSpace K] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]

theorem geometric_ray_log (g : Kˣ →* Multiplicative K)
    (hg : NormalizedLog p (RingHom.id K) g)
    (S U : K → K) (q z chi s L : K)
    (hS : HasDerivAt S (chi * S q) q) (hq : S q ≠ 0)
    (hU : HasDerivAt U 0 0) (hu : U 0 = 1)
    (hs : s ≠ 0) (hz : z ≠ 0) (hσ : ∀ x, S x = x * U x)
    (y : ℕ → K) :
    let H := fun a => s * S (a+q) / (S a * S q)
    (∀ m : ℕ, 0 < m → H (m*z) ≠ 0) →
    (∀ m : ℕ, 0 < m → y (m+1) = y m * y 1 * poincareCocycle H (m*z) z) →
    Tendsto (fun n : ℕ => ((p : K)^n*z*y (p^n) / s - 1) / (p : K)^n)
      atTop (𝓝 L) →
    L = bernardiUpperLog g (y 1*S z*S q/(s*S (z+q))) + chi*z := by
  intro H nz step limit
  have eq : y 1 * S z * S q / (s * S (z+q)) = y 1 / H z := by
    unfold H
    rw [div_div_eq_mul_div,mul_assoc (y 1)]
  rw [eq]
  have h := regularized_fibre_limit p S U q z chi 0 hS hq hU hu
    (by simpa using padic_exp_radius_pos p K)
  simp only [exp_zero,one_pow,one_mul,zero_add] at h
  refine fibre_product_unique p g hg _ _ _ (fun n => S ((p:K)^n*z+q)/(U ((p:K)^n*z)*S q))
    h (limit.congr' (Eventually.of_forall fun n => ?_))
  simp only [cocycle_ray H z y nz step _ (pow_pos hp.out.pos n),Nat.cast_pow]
  unfold H
  rw [hσ ((p : K)^n*z)]
  have hn : (p : K)^n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem marked_central_geometric (g : Kˣ →* Multiplicative K)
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
  have sz := unit _ mem (nq e.val.1)
  have szr : S (z+r) ≠ 0 := by simpa using (nz 1 Nat.one_pos).2
  have ds : HasDerivAt S (chi e.val.2*S r) r := by
    rw [hchi]
    exact disc.ds _ hr sr
  have hn (m : ℕ) (hm : 0 < m) : H (m*z) ≠ 0 :=
    div_ne_zero (mul_ne_zero (hs _) (nz m hm).2) (mul_ne_zero (nz m hm).1 sr)
  have hstep (m : ℕ) (hm : 0 < m) :
      y (m+1) = y m * y 1 * poincareCocycle H (m*z) z := by
    have good (k : ℕ) (hk : 0 < k) :
        GoodChord X Y (k*z) z ∧ GoodChord X Y (k*z+z) r := by
      have hv := nz (k+1) (Nat.succ_pos _)
      rw [Nat.cast_succ,add_mul,one_mul] at hv
      exact ⟨disc.good unit (mm k) mem (nz k hk).1 sz hv.1,
        disc.good unit (B.add_mem (mm k) mem) hr hv.1 sr hv.2⟩
    have hh : (m:K)*(z/2) ∈ B := by
      simpa only [nsmul_eq_mul] using B.nsmul_mem half m
    have hmz : (m:K)*z ∈ B := by
      simpa only [nsmul_eq_mul] using B.nsmul_mem mem m
    have hv := nz (m+1) (Nat.succ_pos _)
    rw [Nat.cast_succ,add_mul,one_mul] at hv
    have eq := disc.cocycle hmz mem hr (by rw [add_div,mul_div_assoc]; exact B.add_mem hh half)
      (by rw [sub_div,mul_div_assoc]; exact B.sub_mem hh half) (hs e.val.2)
      (nz m hm).1 sz sr (nz m hm).2 szr hv.1 hv.2 (good m hm).1 (good m hm).2
    unfold H
    rw [step m hm,eq,mul_one_div]
  have hL := geometric_ray_log p g hg S U r z (chi e.val.2) (s e.val.2) L
    ds sr hU hu (hs _) (nq _) hσ y hn hstep limit
  rw [hy] at hL
  rw [hL,← fibreArgument_frame g S q chi s d D n₀ hs]
  rfl

end
end Q484.HeightGrid
