import Q484.HeightFull.HValueGroup
import Q484.HeightFull.HValuePeriod
import Q484.HeightFull.NormalizedXPeriod
import Q484.HeightFull.HJetComplexInitial
import Q484.HeightFull.HValueModelLaw
namespace Q484.Height
open PowerSeries Q484.HeightGrid Q484.HeightDisk
variable {K L I : Type} [NormedField K] [CharZero K] [NormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2000000
theorem receive_H_period_group (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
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
    (x y b : I → K) (q : L)
    (hx : ∀ i, ‖g (x i)‖ ≤ (p:ℝ)^2) (hy : ∀ i, ‖g (y i)‖ ≤ (p:ℝ)^2)
    (hb : ∀ i, ‖g (b i)‖ ≤ (p:ℝ)^2) (hg₂ : g g₂ = E.c₄/12) (hg₃ : g g₃ = E.c₆/216)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) (hn : q ≠ 0)
        (z t : I → ℂ) (hs : ∀ i, S (z i) ≠ 0)
    (fx : ∀ i, f (x i) = Λ.weierstrassP (z i))
    (fy : ∀ i, f (y i) = Λ.derivWeierstrassP (z i))
    (fb : ∀ i, f (b i) = t i - ζ (z i)) :
    let F' := longX W⁻¹ T E.b₂
    let V := fun i => hValue (initialH F' (g (x i)) (g (y i)) (g (b i)) (g g₂)) q
    let s := q * hValue (sSeries F') q
    let xq := hValue F' q / q^2
    let yq := (-2) * hValue (ySeries F') q / q^3
    (∀ i, ‖V i‖ = 1) ∧
    (∀ i j k, z k = z i + z j → t k = t i + t j →
      let m := g (b i) + g (b j) - g (b k) + (g (y k)-yq)/(2*(g (x k)-xq))
      g (x k) ≠ xq ∧ s ≠ 0 ∧ m ≠ 0 ∧ V k = V i * V j / (-s * m)) ∧
    (∀ i j, z j = -z i → t j = -t i →
      xq ≠ g (x i) ∧ s ≠ 0 ∧ V j = s^2 * (xq-g (x i)) / V i) := by
  intro F' V s xq yq
  obtain ⟨F,hf,_,_,law⟩ := receive_H_period p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃
    E W T h1 h2 h3 h4 h6 hw hflow x y b q hx hy hb hg₂ hg₃ hq hn z t hs fx fy fb
  have ser : ShortSeries (PowerSeries.map f F) (fun q => q^2 * Λ.weierstrassP q) := by
    rw [hf]
    exact shortLaurent_series d ((short_sigma_near d).mono dz)
  exact ⟨law.1, fun i j k hz ht => receive_add Λ d simple zero dz f F ser x y b g₂ hf₂
    z t hs fx fy fb g V s xq yq p law i j k hz ht (hx k),
    receive_neg Λ d simple zero dz f F ser x y b g₂ hf₂ z t hs fx fy fb g V s xq yq p law⟩
#print axioms receive_H_period_group
end Q484.Height
