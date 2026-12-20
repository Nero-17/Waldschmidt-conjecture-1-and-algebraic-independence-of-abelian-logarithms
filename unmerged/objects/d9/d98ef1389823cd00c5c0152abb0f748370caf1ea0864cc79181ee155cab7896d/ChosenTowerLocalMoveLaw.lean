import Q484.HeightFull.ChosenTowerLocalMove
namespace Q484.Signed.Direct
open Q484.Height PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable {k : Type} [Field k] [DecidableEq k] [DecidableEq K]

theorem chosenTowerLocalMoveLaw {I : Type} (D₀ : WeierstrassCurve k) (M : WeierstrassCurve K) {N : ℕ}
    (e : killedBy N M.toAffine.Point ≃+ killedBy N D₀.toAffine.Point)
    (coord : D₀.toAffine.Point → Fin 3 → K) (law : JetModelSlopeLaw D₀ M e (fun a => coord a 0))
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (g₂ g₃ : K) (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (hf₂ : f g₂ = Λ.g₂) (hf₃ : f g₃ = Λ.g₃)
    (pos : 0 < N) (cop : ¬ p ∣ N) (card : Nat.card {P : D₀.toAffine.Point // N • P = 0} = N^2)
    (P : I → D₀.toAffine.Point) (kill : ∀ i, N • P i = 0) (nz : ∀ i, P i ≠ 0)
    (ex : ∀ i, coord (P i) 1 = affineCoords M.toAffine (jetLabelPoint e (P i)) false + M.b₂/12)
    (ey : ∀ i, coord (P i) 2 = 2*affineCoords M.toAffine (jetLabelPoint e (P i)) true +
      M.a₁*affineCoords M.toAffine (jetLabelPoint e (P i)) false + M.a₃)
    [(M.map g).IsElliptic] (W T : PowerSeries L)
    (h1 : ‖g M.a₁‖ ≤ 1) (h2 : ‖g M.a₂‖ ≤ 1) (h3 : ‖g M.a₃‖ ≤ 1)
    (h4 : ‖g M.a₄‖ ≤ 1) (h6 : ‖g M.a₆‖ ≤ 1)
    (hw : LongWEquation (M.map g) W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField (M.map g) W))
    (hg₂ : g g₂ = (M.map g).c₄/12) (hg₃ : g g₃ = (M.map g).c₆/216)
    (arch : ∀ i, ∃ z : ℂ, S z ≠ 0 ∧ f (coord (P i) 1) = Λ.weierstrassP z ∧
      f (coord (P i) 2) = Λ.derivWeierstrassP z)
    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0)
    (shift : I → Fin 2 → L) (values : I → Fin 3 → K)
    (Y : I → (M.map g).toAffine.Point)
    (hz : ∀ i, ‖shift i 0‖ ≤ ((p:ℝ)^6)⁻¹) :
    let E := M.map g
    let V := fun i => jetPointMap M g (jetLabelPoint e (P i))
    (∀ i, Y i = V i + longGroupPoint E W T (shift i 0)) →
    (∀ i, g (values i 0) = affineCoords E.toAffine (Y i) false + E.b₂/12) →
    (∀ i, g (values i 1) = 2*affineCoords E.toAffine (Y i) true +
      E.a₁*affineCoords E.toAffine (Y i) false + E.a₃) →
    (∀ i, g (values i 2) = g (coord (P i) 0) + shift i 1 - longL E W T (shift i 0) -
      longDiskSlope E (V i) (longGroupPoint E W T (shift i 0))) →
    let x := fun i => g (coord (P i) 1)
    let y := fun i => g (coord (P i) 2)
    let b := fun i => g (coord (P i) 0)
    let X₀ := fun i => initialX (x i) (y i) (b i) (g g₂)
    let Y₀ := fun i => initialY (x i) (y i) (b i) (g g₂)
    let B₀ := fun i => initialB (x i) (y i) (b i) (g g₂)
    ∀ i (j : Fin 3), ![jetShift (X₀ i) (shift i 0) 0,jetShift (Y₀ i) (shift i 0) 0,
      jetShiftB (B₀ i) (shift i 0) (shift i 1) 0] j = g (values i j) := by
  intro E V move hx hy hb
  refine chosenTowerLocalMove p (M.map g) W T g g₂ coord P shift values V Y hz move hx hy hb ?_
  intro i
  obtain ⟨z,hs,fx,fy⟩ := arch i
  exact rankArchTorusJetLaw D₀ M e (fun a => coord a 0) law p f g g₂ g₃ Λ d simple zero dz
    hf₂ hf₃ pos cop card (P i) (kill i) (nz i) _ _ (ex i) (ey i) W T h1 h2 h3 h4 h6 hw hflow
    hg₂ hg₃ z (f (coord (P i) 0) + ζ z) hs fx fy (add_sub_cancel_right _ _).symm D u aff d1 d2 d3

#print axioms chosenTowerLocalMoveLaw
end Q484.Signed.Direct
