import Q484.HeightFull.ChosenTowerLocalChord
import Q484.HeightFull.ChosenTowerLocalB
import Q484.HeightFull.ChosenTowerLocalRow
open Q484.Crystal Q484.Upper
namespace Q484.Height
open PowerSeries Q484.HeightGrid Q484.HeightDisk
variable {K L I : Type} [NormedField K] [CharZero K] [NormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2000000
theorem chosenTowerLocalChordB {I : Type} [LinearOrder I] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (g₂ g₃ : K) (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (hf₂ : f g₂ = Λ.g₂) (hf₃ : f g₃ = Λ.g₃)
    (E : WeierstrassCurve L) (W T : PowerSeries L)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0)
    (hg₂ : g g₂ = E.c₄/12) (hg₃ : g g₃ = E.c₆/216)
    (u₀ : I → Fin 3 → K) (c t : I → K) (z : MarkParam I (PairIndex I) → L)
    (bounds : ∀ i, ‖g (u₀ i 0)‖ ≤ (p:ℝ)^3 ∧ ‖g (u₀ i 1)‖ ≤ ((p:ℝ)^3)^2 ∧ ‖g (u₀ i 2)‖ ≤ (p:ℝ)^3)
    (arch : ∀ i, ∃ w, S w ≠ 0 ∧ f (u₀ i 0) = Λ.weierstrassP w ∧ f (u₀ i 1) = Λ.derivWeierstrassP w)
    (localData : ∀ i, let q := z (.inl (.inl (i,0)))
      ‖q‖ ≤ ((p:ℝ)^6)⁻¹ ∧ q ≠ 0 ∧
      (g (c i))⁻¹ = hValue (longX W⁻¹ T E.b₂) q / q^2 ∧
      g (t i) = (-2)*hValue (ySeries (longX W⁻¹ T E.b₂)) q / q^3 ∧
      z (.inr i) = q⁻¹ + hValue (derivative (sigmaLog (longX W⁻¹ T E.b₂))) q) :
    let row := fun j : PairIndex I => j.val.1
    let col := fun j : PairIndex I => j.val.2
    let y := fun i r => g (u₀ i r)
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
  intro row col y j a v q
  obtain ⟨w,hs,fx,fy⟩ := arch (row j)
  obtain ⟨hx,hy,hb⟩ := bounds (row j)
  obtain ⟨hq,hn,hc,ht,hz⟩ := localData (col j)
  have fb : f (u₀ (row j) 2) = f (u₀ (row j) 2) + ζ w - ζ w := (add_sub_cancel_right _ _).symm
  obtain ⟨eq,ne,hx',hy'⟩ := chosenTowerLocalChord p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃
    E W T h1 h2 h3 h4 h6 hw hflow _ _ _ q hx hy hb hg₂ hg₃ hq hn w _ hs fx fy fb D u aff d1 d2 d3 a v hc ht
  exact ⟨eq,ne,hx',hy',chosenTowerLocalB p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃
    E W T h1 h2 h3 h4 h6 hw hflow _ _ _ q hx hy hb hg₂ hg₃ hq hn w _ hs fx fy fb a v _ hc ht hz ne⟩
#print axioms chosenTowerLocalChordB
end Q484.Height
