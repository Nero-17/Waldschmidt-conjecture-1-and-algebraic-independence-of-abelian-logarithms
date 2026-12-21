import Q484.HeightComplex.DyadicGeometry

namespace Q484.Height
open Q484.Mixed Q484.FourierCut
noncomputable section
variable {d N : ℕ} [NeZero N]

def hpRealCenter (x : HpGrid d N) := gridPoint (residuePoint x.toAdd)
def hpComplexCenter (x : HpGrid d N) : Fin d → ℂ := fun i => (hpRealCenter x i : ℂ)

/-- Complex balls over the interior of the real neighbourhood of good
grid points remain within four radii of a good complex grid point. -/
theorem hp_open_grid (hd : 0 < d) (bad : Finset (HpGrid d N)) {r ε : ℝ}
    (hr : 0 < r) (hre : r ≤ ε) (hr1 : r ≤ 1)
    (edge : ∀ x ∉ bad, ∀ i, 8*ε ≤ hpRealCenter x i ∧ hpRealCenter x i ≤ 1-8*ε) :
    ∃ Ω : Set (Fin d → ℝ),
      (∀ x ∉ bad, 3*r ≤ Metric.infDist (hpRealCenter x) Ωᶜ) ∧
      (∀ y ∈ Ω, ∀ i, ε ≤ y i ∧ y i ≤ 1 - ε) ∧
      ∀ z ∈ dyadicBallUnion Ω r r, ‖z‖ ≤ 2 ∧
        ∃ x ∉ bad, dist z (hpComplexCenter x) ≤ 4*r := by
  let Ω : Set (Fin d → ℝ) := {y | ∃ x ∉ bad, dist (hpRealCenter x) y < 3*r}
  have hu (y) (hy : y ∈ Ω) (i : Fin d) : ε ≤ y i ∧ y i ≤ 1 - ε := by
    obtain ⟨x,hx,h⟩ := hy
    have h' := (dist_le_pi_dist (hpRealCenter x) y i).trans h.le
    rw [Real.dist_eq, abs_le] at h'
    obtain ⟨hl,hh⟩ := edge x hx i
    constructor <;> linarith
  refine ⟨Ω, ?_, hu, ?_⟩
  · intro x hx
    have hn : (Ωᶜ).Nonempty := by
      refine ⟨0, ?_⟩
      intro h
      exact (hr.trans_le hre).not_ge (hu 0 h ⟨0,hd⟩).1
    apply (Metric.le_infDist hn).mpr
    intro y hy
    exact le_of_not_gt fun h => hy ⟨x,hx,h⟩
  · rintro z ⟨y,hy,hz⟩
    have hmem : y ∈ Ω := by
      by_contra h
      rw [Metric.infDist_zero_of_mem (show y ∈ Ωᶜ from h)] at hy
      exact hr.not_ge hy.le
    let w := fun j => (y j : ℂ)
    have hw : ‖w‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      obtain ⟨hl,hh⟩ := hu y hmem i
      dsimp [w]
      rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
      constructor <;> linarith
    have hzw : dist z w ≤ r := Metric.mem_closedBall.mp hz
    obtain ⟨x,hx,hxy⟩ := hmem
    have hwx : dist w (hpComplexCenter x) ≤ 3*r := by
      apply (dist_pi_le_iff (by positivity : 0 ≤ 3*r)).mpr
      intro i
      change dist (y i : ℂ) (hpRealCenter x i : ℂ) ≤ _
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
      exact (dist_le_pi_dist y (hpRealCenter x) i).trans ((dist_comm _ _).le.trans hxy.le)
    refine ⟨?_,x,hx,?_⟩
    · rw [← dist_zero_right]
      have h₀ : dist w 0 ≤ 1 := by simpa using hw
      linarith [dist_triangle z w 0]
    · linarith [dist_triangle z w (hpComplexCenter x)]

end
end Q484.Height
