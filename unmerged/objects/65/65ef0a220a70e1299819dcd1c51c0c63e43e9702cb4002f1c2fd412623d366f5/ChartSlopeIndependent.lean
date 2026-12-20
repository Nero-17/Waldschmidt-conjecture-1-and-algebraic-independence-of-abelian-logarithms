import Q484.HeightFull.ChartSlopeBernardi

namespace Q484.HeightGrid
open Q484.Height Q484.Mixed Q484.Signed Filter Topology
noncomputable section
variable {I K : Type} [LinearOrder I] [NontriviallyNormedField K] [CharZero K]

theorem independent_positive_sum {q : I → K}
    (h : LinearIndependent ℤ q ∨ LinearIndependent ℚ q) (i j : I) (m : ℕ) (hm : 0 < m) :
    (m : K)*q i + q j ≠ 0 := by
  have li : LinearIndependent ℤ q := by
    rcases h with h|h
    · exact h
    · apply linearIndependent_iff'.mpr
      intro s c e k hk
      have a := linearIndependent_iff'.mp h s (fun t => (c t : ℚ)) (by simpa [Rat.smul_def] using e) k hk
      exact_mod_cast a
  by_cases eq : i = j
  · subst j
    rw [← add_one_mul]
    exact mul_ne_zero (by exact_mod_cast (Nat.succ_ne_zero m)) (li.ne_zero i)
  intro e
  have a := linearIndependent_iff'.mp li {i,j} (fun k => if k = i then (m:ℤ) else 1)
    (by simpa [eq,Ne.symm eq,zsmul_eq_mul] using e) j (by simp)
  simp [Ne.symm eq] at a

variable [CompleteSpace K] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
theorem marked_central_independent (g : Kˣ →* Multiplicative K)
    (hg : NormalizedLog p (RingHom.id K) g) :
    ∃ V ∈ 𝓝 (1 : K), ∀ (S U A X Y ζ : K → K) (B : AddSubgroup K) (q chi s d : I → K) (D : PairIndex I → K)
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
    y 1 / H (q e.val.1) ∈ V →
    Tendsto (fun n : ℕ => ((p : K)^n*q e.val.1*y (p^n) / s e.val.2 - 1) / (p : K)^n)
      atTop (𝓝 L) →
    (n₀ : K) * L = chartArgument (fun j : PairIndex I => j.val.1) (fun j => j.val.2) n₀
      (cmReceivingFrame g S q chi s d D 0) (some (.inr e)) := by
  obtain ⟨V,hV,main⟩ := marked_central_slope (I := I) p g hg
  refine ⟨V,hV,?_⟩
  intro S U A X Y ζ B q chi s d D e n₀ L y H z r disc hs half hr li unit hchi hU hu hσ hy step near limit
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
    hy nz ?_ step near limit
  intro m hm
  have hv := nz (m+1) (Nat.succ_pos _)
  rw [Nat.cast_succ,add_mul,one_mul] at hv
  exact ⟨disc.good unit (mm m) mem (nz m hm).1 (unit _ mem (nq _)) hv.1,
    disc.good unit (B.add_mem (mm m) mem) hr hv.1 sr hv.2⟩

end
end Q484.HeightGrid

