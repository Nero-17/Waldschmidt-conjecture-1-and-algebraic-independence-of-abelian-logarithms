import Q484.JointCrystal.ManyPairModeReady
import Q484.JointCrystal.ManyPairModeGeometry
open Q484.CompareFull Q484.Scales Q484.Smooth Q484.FourierCut Filter
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Matrix
noncomputable section
set_option maxHeartbeats 2300000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (h : Fin d ≃ Letter ι) (A : Q484.CrystalFull.Frame ℂ) (U : ι → Q484.CrystalFull.Frame ℂ)
local notation "τ" => (2*Real.pi*Complex.I : ℂ)

theorem manyPairBalls {n b₀ : ℕ}
    (E : Option ι × Fin 2 → EllipticChart (fun _ : Option ι × Fin 2 => Empty))
    (periods : Option ι × Fin 2 → FW.Periods)
    (Λ η : Option ι × Fin 2 → ℤ × ℤ →+ ℂ)
    (hΛ : ∀ (i : Option ι × Fin 2) (r : Fin 2), τ * (i.1.elim A U)⁻¹ 0 r =
      Λ i (if r = 0 then (1,0) else (0,1)))
    (hη : ∀ (i : Option ι × Fin 2) (r : Fin 2), τ * (i.1.elim A U)⁻¹ 1 r =
      η i (if r = 0 then (1,0) else (0,1)))
    (sigma : ∀ i, SigmaPeriods (E i).S (Λ i) (η i))
    (period_eq : ∀ i k, Λ i k = FW.period (periods i) k)
    (zeros : ∀ i z, (E i).S z = 0 → ∃ k, z = FW.period (periods i) k)
    (hn : 1 ≤ n) (hv₀ : 154 ≤ b₀) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^(2*n))],
      ∃ (bad : Finset (Fin d → ZMod (m^(2*n)))) (Ω : Set (Fin d → ℝ)) (η : ℝ),
        0 < η ∧ (smoothR m^((b₀:ℝ)+1))⁻¹ ≤ η ∧
        bad.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card (Fin d → ZMod (m^(2*n))) ∧
        (∀ y ∉ bad, 3*η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d (m^(2*n)) y)) Ωᶜ) ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Ω, ∀ j, δ ≤ y j ∧ y j ≤ 1-δ) ∧
        generatorBalls ((manyPairForms h A U).manyChart E) Ω η
          (smoothR m^((b₀:ℝ)+1))⁻¹ ((2:ℝ)^⌈smoothR m^2⌉₊) := by
  obtain ⟨_,_,geom⟩ := manyPairModeReady h A U E periods Λ η hΛ hη sigma period_eq zeros
    (le_refl 1) hv₀
  have hU := exp_little (F := fun m : ℕ => (auxU 1 m:ℝ)) (G := smoothR)
    ((U_pos 1).mono fun _ hi => Nat.cast_pos.mpr hi) smooth_top (U_log 1)
    1 (show (0:ℝ) < 1 by norm_num)
  filter_upwards [geom, smooth_top.eventually (eventually_ge_atTop 1),
    grid_size (k := 1) (by decide) 1, hU.def zero_lt_one] with m ge hr hp hu
  intro inst
  have hu' : (auxU 1 m:ℝ) ≤ |smoothR m| := by
    simpa only [Real.rpow_one,Real.norm_eq_abs,Nat.abs_cast,one_mul] using hu
  rw [abs_of_pos (smoothR_pos _)] at hu'
  change 1 ≤ smoothR m at hr
  have ht : auxU 1 m ≤ ⌈smoothR m^2⌉₊ := by
    have hh := (hu'.trans (le_self_pow₀ hr (by decide : (2:ℕ) ≠ 0))).trans (Nat.le_ceil _)
    exact_mod_cast hh
  have mass : (m:ℝ)^1 ≤ (2:ℝ)^⌈smoothR m^2⌉₊ := by
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht)
    exact_mod_cast hp
  have g := ge (2*n) (by omega) (fun _ => True) (fun _ _ => trivial)
  obtain ⟨bad,Ω,r,hbad,_,hpoint,hr₀,hr₁,hbox,balls⟩ := manyBoxGeometry g.box hr mass
  exact ⟨bad,Ω,r,hr₀,hr₁,hbad,hpoint,hbox,balls⟩

#print axioms manyPairBalls
end
end Q484.JointCrystal
