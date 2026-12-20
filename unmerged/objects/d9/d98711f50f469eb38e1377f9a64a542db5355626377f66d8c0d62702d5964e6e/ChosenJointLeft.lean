import Q484.HeightComplex.FrameModel
import Q484.HeightFull.ChosenRankAlpha
import Q484.HeightComplex.PointGrid
import Q484.HeightComplex.PointModel
import Q484.HeightComplex.ChartScaled
import Q484.HeightComplex.ChartBalls

namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open MarkedProjection ComplexFactor
variable {I K F β : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)] [Field K] [Field F] [Algebra K F]
    {d N J ℓ H bits D k m : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "A₀" => JetIndex d J × G
local notation "R₀" => Fin k × β
local notation "U" => (Fin k × β) × BoundedFrequency d m

theorem chosenJointLeft (τ : F →+* ℂ) (ζ : F) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (E₀ : EllipticChart J₀) (e : AnalyticIndex J₀ ≃ Fin d)
    (P₀ : Matrix (Fin d) (Fin d) ℂ) (s : Fin d → Bool) (hP : IsUnit P₀.det)
    (g₂ : K) (Y : ∀ i, J₀ i → K) (h₂ : τ (algebraMap K F g₂) = E₀.g₂)
    (hY : ∀ i j, τ (algebraMap K F (Y i j)) = E₀.Y (E₀.q i j))
    (ok : G → Prop) (v : G → Values (F := F) J₀)
    (q : BoundedFrequency d m → MvPolynomial (Unit × P J₀) K)
    (bad : Finset G) (T : ℕ) (R : ℝ) (hr : 2^40 ≤ R)
    {Ω : Set (Fin d → ℝ)} {η ρ δ A B C ε V : ℝ}
    (X₀ : Set (Fin d → ℂ))
    (hX : ∀ x ∉ bad, ∀ z ∈ Metric.closedBall
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)) ρ, z ∈ X₀) :
    let Z := periodForms e P₀ s
    let M := fun _ : Fin k => jetSymbol
      (algebraicMatrix e (fun i j => E₀.ζ (E₀.q i j)) E₀.q P₀ s)
    let W := fun i => frameW g₂ Y (standardFrame (L := K) e i)
    let point := fun x => MarkedProjection.point (ok x) (v x)
    let denom := MarkedProjection.denom J₀
    let b := Z.chart E₀
    (∀ x, ok x → GridValues τ (v x) Z E₀
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ))) →
    (∀ u, (q u).totalDegree ≤ D) → (1 ≤ B) → (generatorBalls b Ω η ρ B) →
    (∀ u e, ‖(τ.comp (algebraMap K F)) ((q u).coeff e)‖ ≤ Real.exp A) →
    ((((D:ℝ)+1)^Fintype.card (Unit × P J₀) * Real.exp A) * B^D ≤ (2:ℝ)^H) →
    (0 < η) → (0 < ρ) → (0 < δ) →
    (∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ) →
    (0 < ℓ) → (1 ≤ C) → (8 * ((bits : ℝ) / ρ + 2 * bits / η) ≤ ℓ) →
    ((2 : ℝ) ^ H * (C * (2 * ℓ)) ^ J * (4 * (ℓ : ℝ) + 1) ^ d ≤ 2 ^ bits) →
    (J + d < bits) → (2 * Real.pi ≤ C) →
    (∀ r i, (∑ j, ‖symbolDirections (M r) i j‖) * (2 * Real.pi) ≤ C) →

    (bad.card * ⌊R⌋₊^40 ≤ Fintype.card G) →
    (∀ x ∉ bad, ok x) →
    (∀ x ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ωᶜ) →
    (1 ≤ V) →
    (∀ r i, (J : ℝ)*‖symbolDirections (M r) i‖ ≤ ρ*V) →
    (ε * V^J ≤ (2:ℝ)^(-((m:ℝ)*R^T))) →
    (∀ u x, x ∈ X₀ → ‖eval (b x) (MvPolynomial.map (τ.comp (algebraMap K F)) (q u)) -
      Complex.exp (sourceModeLinear u x)‖ ≤ ε) →
    let values := fun u y => jetAtPoint denom W q (point y) u
    let raw := fun u => productJet J (values u)
    let deleted := Fintype.card (JetIndex d J) * (Fintype.card G / ⌊R⌋₊^40)
    (deleted:ℝ) ≤ 1*(R^30)⁻¹*Fintype.card (A₀) ∧
    ∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ (r : R₀) (w : BoundedFrequency d m),
      ∃ L E : Matrix A₀ A₀ ℂ, (raw w).map τ =
        frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
          (fun t => M t.1) J r w + L + E ∧
        L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*R^T)) := by
  intro Z M W point denom b hval hD hB hz ha hm hη hρ hδ hu hl hc hcut cost hd hC hdir
    hcard hgood hdist hV hv herr hsmall values raw deleted
  have h₁ : 1 ≤ R := le_trans (by norm_num) hr
  have hbad : Fintype.card (JetIndex d J) * bad.card ≤ deleted :=
    Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (pow_pos (Nat.floor_pos.mpr h₁) _)).mpr hcard)
  constructor
  · have h₃₁ : (deleted:ℝ)*R^31 ≤ Fintype.card (A₀) := by
      rw [Fintype.card_prod]
      exact Q484.ReceivingFull.chosen_deleted_alpha _ _ hr
    rw [one_mul,mul_comm,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h₁ (by decide : 30 ≤ 31)) (Nat.cast_nonneg _)).trans h₃₁)
  · exact (hpFrameModel (k:=k) (β:=β) (m:=m) (J:=J) (D:=D) (H:=H) (ℓ:=ℓ) (bits:=bits)
      τ ζ hζ E₀ e P₀ s hP g₂ Y h₂ hY ok v (fun u => q u.2) bad deleted ⌊R⌋₊ X₀ hX
      hval (fun u => hD u.2) hB hz (fun u => ha u.2) hm hη hρ hδ hu hl hc hcut cost hd hC hdir
      hbad hcard hgood hdist (by positivity) hV hv herr (fun u => hsmall u.2) le_rfl le_rfl).1
#print axioms chosenJointLeft
end Q484.Height
