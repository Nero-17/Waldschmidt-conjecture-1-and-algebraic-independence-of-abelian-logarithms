import Q484.JointCrystal.ManyNodeSignedFrame
import Q484.HeightComplex.PointManyGrid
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
open MarkedProjection ComplexFactor Q484.JointCrystal
variable {I K F β : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)] [Field K] [Field F] [Algebra K F]
    {d N J ℓ H bits D k m : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "A₀" => JetIndex d J × G
local notation "R₀" => Fin k × β
local notation "U" => (Fin k × β) × BoundedFrequency d m

theorem hpPureManyFrameModel (τ : F →+* ℂ) (ζ : F) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (E₀ : I → EllipticChart J₀) (Z₀ : FrameForms J₀ d) (a : Fin d → Frame J₀ K) (M₁ : Matrix (Fin d) (Fin d) ℂ)
    (hx : ∀ l, Z₀.x (symbolDirections M₁ l) = τ (algebraMap K F (a l).scalar))
    (hz' : ∀ i l, Z₀.z i (symbolDirections M₁ l) = τ (algebraMap K F ((a l).z i)))
    (ht : ∀ i l, Z₀.t i (symbolDirections M₁ l) = τ (algebraMap K F ((a l).t i)))
    (hg : ∀ i j l, Z₀.γ i j (symbolDirections M₁ l) =
      τ (algebraMap K F ((a l).alpha i j)) - (E₀ i).ζ ((E₀ i).q i j) * τ (algebraMap K F ((a l).z i)) +
        (E₀ i).q i j * τ (algebraMap K F ((a l).t i)))
    (g₂ : I → K) (Y : ∀ i, J₀ i → K) (h₂ : ∀ i, τ (algebraMap K F (g₂ i)) = (E₀ i).g₂)
    (hY : ∀ i j, τ (algebraMap K F (Y i j)) = (E₀ i).Y ((E₀ i).q i j))
    (ok : G → Prop) (v : G → Values (F := F) J₀)
    (q : U → MvPolynomial (Unit × P J₀) K)
    (bad : Finset G) (deleted R : ℕ)
    {Ω : Set (Fin d → ℝ)} {η ρ δ A B C ε Δ V localErr localMass : ℝ}
    (X₀ : Set (Fin d → ℂ))
    (hX : ∀ x ∉ bad, ∀ z ∈ Metric.closedBall
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)) ρ, z ∈ X₀) :
    let Z := Z₀
    let M := fun _ : Fin k => M₁
    let W := fun i => frameManyW g₂ Y (a i)
    let point := fun x => MarkedProjection.point (ok x) (v x)
    let denom := MarkedProjection.denom J₀
    let b := Z.manyChart E₀
    (∀ x, ok x → GridManyValues τ (v x) Z E₀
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
    (Fintype.card (JetIndex d J) * bad.card ≤ deleted) →
    (bad.card * R^40 ≤ Fintype.card G) →
    (∀ x ∉ bad, ok x) →
    (∀ x ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ωᶜ) →
    (0 ≤ Δ) → (1 ≤ V) →
    (∀ r i, (J : ℝ)*‖symbolDirections (M r) i‖ ≤ ρ*V) →
    (ε * V^J ≤ Δ) →
    (∀ u x, x ∈ X₀ → ‖eval (b x) (MvPolynomial.map (τ.comp (algebraMap K F)) (q u)) -
      Complex.exp (sourceModeLinear u.2 x)‖ ≤ ε) →
    ((Fintype.card (A₀):ℝ)*(1/2:ℝ)^bits ≤ localErr) →
    ((2*(m:ℝ)^2+1)^d * 2^H ≤ localMass) →
    let a := fun (u : U) (x : Fin d → ZMod N) => jetAtPoint denom W q (point (.ofAdd x)) u
    (∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ (r : R₀) (w : BoundedFrequency d m),
      ∃ L E : Matrix A₀ A₀ ℂ, (productJet J (fun x : G => a (r,w) x.toAdd)).map τ =
        frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
          (fun t => M t.1) J r w + L + E ∧
        L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ Δ) ∧
    ∀ (r : R₀) (w : BoundedFrequency d m),
      ∃ (pol : (Fin d → ℕ) → MvPolynomial (Unit × P J₀) K)
        (chart cut : Finset G) (Ω' : Set (Fin d → ℝ)) (η' : ℝ) (H' bits' : ℕ)
        (f : (Fin d → ℂ) → ℂ),
      chart.card * R^40 ≤ Fintype.card G ∧ cut.card * R^40 ≤ Fintype.card G ∧
      retainedJets Ω' η' ℓ H' bits' J (symbolDirections (M r.1)) f ∧
      (Fintype.card (A₀):ℝ)*(1/2:ℝ)^bits' ≤ localErr ∧
      (2*(m:ℝ)^2+1)^d * 2^H' ≤ localMass ∧
      (∀ x ∉ cut, 3 * η' ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ω'ᶜ) ∧
      (∀ x ∉ chart, ∀ t, point x t (denom t) ≠ 0) ∧
      (∀ x, (∀ t, point x t (denom t) ≠ 0) → ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
        a (r,w) x.toAdd i = orbitBaseJet denom (point x) (pol i)) ∧
      ∀ x, (∀ t, point x t (denom t) ≠ 0) →
        3 * η' ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ω'ᶜ →
        ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
          τ (a (r,w) x.toAdd i) = holoMultiDeriv (symbolDirections (M r.1)) i f
            (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)) / ∏ j, ((i j).factorial : ℂ) := by
  intro Z M W point denom b hval hD hB hz ha hm hη hρ hδ hu hl hc hcut cost hd hC hdir
    hbad hcard hgood hdist hΔ hV hv herr hsmall hbits hmass
  have hgrid := pointManyGrid τ g₂ Y a Z E₀ M ok v
    (fun x => Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ω η h₂ hY
    (fun _ => hx) (fun _ => hz') (fun _ => ht) (fun _ => hg) hval
  exact hpPointModel τ ζ hζ denom W q point M b hD hB hz ha hm hη hρ hδ hu hl hc hcut
    cost hd hC hdir hgrid bad deleted R hbad hcard
    (fun x h => (valid (ok x) (v x)).mpr (hgood x h)) hdist hΔ hV hv herr
    (fun r w x h z hz' => hsmall (r,w) z (hX x h z hz')) hbits hmass

#print axioms hpPureManyFrameModel
end Q484.Height




