import Q484.HeightFull.ChartSlopeDisc

namespace Q484.HeightGrid
open Q484.Height Q484.Mixed Q484.Signed Filter Topology
noncomputable section
variable {I K : Type} [LinearOrder I] [NontriviallyNormedField K] [CharZero K]
    [CompleteSpace K] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]

theorem marked_central_slope (g : Kˣ →* Multiplicative K)
    (hg : NormalizedLog p (RingHom.id K) g) :
    ∃ V ∈ 𝓝 (1 : K), ∀ (S U A X Y ζ : K → K) (B : AddSubgroup K) (q chi s d : I → K) (D : PairIndex I → K)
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
    y 1 / H (q e.val.1) ∈ V →
    Tendsto (fun n : ℕ => ((p : K)^n*q e.val.1*y (p^n) / s e.val.2 - 1) / (p : K)^n)
      atTop (𝓝 L) →
    (n₀ : K) * L = chartArgument (fun j : PairIndex I => j.val.1) (fun j => j.val.2) n₀
      (cmReceivingFrame g S q chi s d D 0) (some (.inr e)) := by
  obtain ⟨V,hV,main⟩ := marked_central_coordinate (I := I) p g hg
  refine ⟨V,hV,?_⟩
  intro S U A X Y ζ B q chi s d D e n₀ L y H z r disc hs half hr sr hchi hU hu hσ hy nz good step near limit
  have sz : S z ≠ 0 := by simpa using (nz 1 Nat.one_pos).1
  have szr : S (z+r) ≠ 0 := by simpa using (nz 1 Nat.one_pos).2
  have hz : z ≠ 0 := fun h => sz (h ▸ disc.zero)
  have mem : z ∈ B := by
    rw [show z = z/2+z/2 by ring]
    exact B.add_mem half half
  refine main S U q chi s d D e n₀ L y hs hz sr ?_ hU hu hσ hy ?_ ?_ near limit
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

end
end Q484.HeightGrid
