import Q484.HeightFull.ChosenTowerLocalBounds
import Q484.HeightFull.ChosenTowerLocalChordB
import Q484.HeightFull.ChosenTowerLocalMoveLaw
open Q484.Upper
namespace Q484.Signed.Direct
open Q484.Height PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable {k : Type} [Field k] [DecidableEq k] [DecidableEq K]

theorem chosenTowerLocalReal {I : Type} [LinearOrder I] (D₀ : WeierstrassCurve k) (M : WeierstrassCurve K) {N : ℕ}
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
    (hz : ∀ i a, ‖shift i a‖ ≤ ((p:ℝ)^6)⁻¹)
    (c t : I → K) (z : MarkParam I (PairIndex I) → L)
    (arch₁ : ∀ i, ∃ w, S w ≠ 0 ∧ f (values i 0) = Λ.weierstrassP w ∧ f (values i 1) = Λ.derivWeierstrassP w)
    (localData : ∀ i, let q := z (.inl (.inl (i,0)))
      ‖q‖ ≤ ((p:ℝ)^6)⁻¹ ∧ q ≠ 0 ∧
      (g (c i))⁻¹ = hValue (longX W⁻¹ T (M.map g).b₂) q / q^2 ∧
      g (t i) = (-2)*hValue (ySeries (longX W⁻¹ T (M.map g).b₂)) q / q^3 ∧
      z (.inr i) = q⁻¹ + hValue (derivative (sigmaLog (longX W⁻¹ T (M.map g).b₂))) q) :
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
    (∀ i (j : Fin 3), ![jetShift (X₀ i) (shift i 0) 0,jetShift (Y₀ i) (shift i 0) 0,
      jetShiftB (B₀ i) (shift i 0) (shift i 1) 0] j = g (values i j)) ∧
    (∀ i, ‖g (values i 0)‖ ≤ (p:ℝ)^3 ∧ ‖g (values i 1)‖ ≤ ((p:ℝ)^3)^2 ∧ ‖g (values i 2)‖ ≤ (p:ℝ)^3) ∧
    let row := fun j : PairIndex I => j.val.1
    let col := fun j : PairIndex I => j.val.2
    let y := fun i r => g (values i r)
    ∀ j,
      let a := (g (c (col j)))⁻¹
      let v := g (t (col j))
      let q := z (.inl (.inl (col j,0)))
      let X₀ := y (row j) 0
      let Y₀ := y (row j) 1
      let B := y (row j) 2
      let U := jetShift (initialX X₀ Y₀ B (g g₂)) q 0
      let W₁ := jetShift (initialY X₀ Y₀ B (g g₂)) q 0
      Y₀^2 - 4*X₀^3 + 2*(g g₂/2)*X₀ = v^2 - 4*a^3 + 2*(g g₂/2)*a ∧
      X₀ ≠ a ∧ (X₀-a)^2*(U+X₀+a)=(Y₀-v)^2/4 ∧ (X₀-a)*(W₁+Y₀)=(Y₀-v)*(X₀-U) ∧
      jetShiftB (initialB X₀ Y₀ B (g g₂)) q 0 0 = B - z (.inr (col j)) - (Y₀-v)/(2*(X₀-a)) := by
  intro E V move hx hy hb x y b X₀ Y₀ B₀
  have moved := chosenTowerLocalMoveLaw D₀ M e coord law p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃
    pos cop card P kill nz ex ey W T h1 h2 h3 h4 h6 hw hflow hg₂ hg₃ arch D u aff d1 d2 d3
    shift values Y (fun i => hz i 0) move hx hy hb
  have bounds := chosenTowerLocalBounds D₀ M e coord law p g g₂ pos cop card P kill nz ex ey
    h1 h2 h3 h4 h6 hg₂ shift values hz moved
  exact ⟨moved,bounds,chosenTowerLocalChordB p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃
    E W T h1 h2 h3 h4 h6 hw hflow D u aff d1 d2 d3 hg₂ hg₃ values c t z bounds arch₁ localData⟩
#print axioms chosenTowerLocalReal
end Q484.Signed.Direct
