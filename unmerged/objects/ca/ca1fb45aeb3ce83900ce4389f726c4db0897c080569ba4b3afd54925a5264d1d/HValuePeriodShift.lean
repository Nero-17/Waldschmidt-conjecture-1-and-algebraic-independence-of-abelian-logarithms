import Q484.HeightFull.HValuePeriodGroup
import Q484.HeightFull.GridPeriodInitial
namespace Q484.Height
open PowerSeries Q484.HeightGrid Q484.HeightDisk
variable {K L I : Type} [NormedField K] [CharZero K] [NormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2000000
theorem receive_H_period_shift (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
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
        (z t : I → ℂ)
    (periods η : ℤ × ℤ →+ ℂ)
    (shift : ∀ i a, S (z i + periods a) ≠ 0 ∧ f (x i) = Λ.weierstrassP (z i + periods a) ∧
      f (y i) = Λ.derivWeierstrassP (z i + periods a) ∧ f (b i) = t i + η a - ζ (z i + periods a)) :
    let F' := longX W⁻¹ T E.b₂
    let V := fun i => hValue (initialH F' (g (x i)) (g (y i)) (g (b i)) (g g₂)) q
    let s := q * hValue (sSeries F') q
    let xq := hValue F' q / q^2
    let yq := (-2) * hValue (ySeries F') q / q^3
    (∀ i, ‖V i‖ = 1) ∧
    (∀ i j k a, z k = z i + z j + periods a → t k = t i + t j + η a →
      let m := g (b i) + g (b j) - g (b k) + (g (y k)-yq)/(2*(g (x k)-xq))
      g (x k) ≠ xq ∧ s ≠ 0 ∧ m ≠ 0 ∧ V k = V i * V j / (-s * m)) ∧
    (∀ i j a, z j = -z i + periods a → t j = -t i + η a →
      xq ≠ g (x i) ∧ s ≠ 0 ∧ V j = s^2 * (xq-g (x i)) / V i) := by
  intro F' V s xq yq

  have law := receive_H_period_group p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃
    E W T h1 h2 h3 h4 h6 hw hflow
    (fun i : I × (ℤ × ℤ) => x i.1) (fun i => y i.1) (fun i => b i.1) q
    (fun i => hx i.1) (fun i => hy i.1) (fun i => hb i.1) hg₂ hg₃ hq hn
    (fun i => z i.1 + periods i.2) (fun i => t i.1 + η i.2)
    (fun i => (shift i.1 i.2).1) (fun i => (shift i.1 i.2).2.1)
    (fun i => (shift i.1 i.2).2.2.1) (fun i => (shift i.1 i.2).2.2.2)
  refine ⟨fun i => law.1 (i,0),?_⟩
  exact periodGroupDescend z t periods η
    (fun i j k =>
      let m := g (b i) + g (b j) - g (b k) + (g (y k)-yq)/(2*(g (x k)-xq))
      g (x k) ≠ xq ∧ s ≠ 0 ∧ m ≠ 0 ∧ V k = V i * V j / (-s * m))
    (fun i j => xq ≠ g (x i) ∧ s ≠ 0 ∧ V j = s^2 * (xq-g (x i)) / V i)
    law.2.1 law.2.2

#print axioms receive_H_period_shift
end Q484.Height

