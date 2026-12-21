import Q484.HeightComplex.RetainedChart

namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {T P K F β : Type} [Fintype T] [Fintype P] [Field K] [Field F] [Algebra K F]
    {d N J ℓ H bits D k m : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "A₀" => JetIndex d J × G
local notation "R₀" => Fin k × β
local notation "U" => (Fin k × β) × BoundedFrequency d m

theorem hpPointModel (τ : F →+* ℂ) (ζ : F) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (denom : T → P) (W : Fin d → T × P → MvPolynomial (T × P) K)
    (q : U → MvPolynomial (T × P) K) (point : G → T → P → F)
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (b : (Fin d → ℂ) → T × P → ℂ)
    {Ω : Set (Fin d → ℝ)} {η ρ δ A B C : ℝ}
    (hD : ∀ u, (q u).totalDegree ≤ D) (hB : 1 ≤ B) (hz : generatorBalls b Ω η ρ B)
    (ha : ∀ u e, ‖(τ.comp (algebraMap K F)) ((q u).coeff e)‖ ≤ Real.exp A)
    (hm : (((D:ℝ)+1)^Fintype.card (T × P) * Real.exp A) * B^D ≤ (2:ℝ)^H)
    (hη : 0 < η) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hu : ∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ)
    (hl : 0 < ℓ) (hc : 1 ≤ C) (hcut : 8 * ((bits : ℝ) / ρ + 2 * bits / η) ≤ ℓ)
    (cost : (2 : ℝ) ^ H * (C * (2 * ℓ)) ^ J * (4 * (ℓ : ℝ) + 1) ^ d ≤ 2 ^ bits)
    (hd : J + d < bits) (hC : 2 * Real.pi ≤ C)
    (hdir : ∀ r i, (∑ j, ‖symbolDirections (M r) i j‖) * (2 * Real.pi) ≤ C)
    (hgrid : ∀ x, (∀ t, point x t (denom t) ≠ 0) →
      3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ωᶜ →
      let p := fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)
      (∀ j : T × P, τ (point x j.1 j.2 / point x j.1 (denom j.1)) = b p j) ∧
      ∀ r (z : Fin d → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
        HasDerivAt (fun a : ℂ => b (p + ∑ i, (a • z) i • symbolDirections (M r) i) j)
          (∑ i, z i * eval (b (p + ∑ l, (t • z) l • symbolDirections (M r) l))
            (MvPolynomial.map (τ.comp (algebraMap K F)) (W i j))) t)
    (bad : Finset G) (deleted R : ℕ)
    (hbad : Fintype.card (JetIndex d J) * bad.card ≤ deleted)
    (hcard : bad.card * R^40 ≤ Fintype.card G)
    (hgood : ∀ x ∉ bad, ∀ t, point x t (denom t) ≠ 0)
    (hdist : ∀ x ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ωᶜ)
    {ε Δ V localErr localMass : ℝ} (hΔ : 0 ≤ Δ) (hV : 1 ≤ V)
    (hv : ∀ r i, (J : ℝ)*‖symbolDirections (M r) i‖ ≤ ρ*V)
    (herr : ε * V^J ≤ Δ)
    (hsmall : ∀ (r : R₀) w, ∀ x ∉ bad, ∀ z ∈ Metric.closedBall
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)) ρ,
      ‖eval (b z) (MvPolynomial.map (τ.comp (algebraMap K F)) (q (r,w))) -
         Complex.exp (sourceModeLinear w z)‖ ≤ ε)
    (hbits : (Fintype.card (A₀):ℝ)*(1/2:ℝ)^bits ≤ localErr)
    (hmass : (2*(m:ℝ)^2+1)^d * 2^H ≤ localMass) :
    let a := fun (u : U) (x : Fin d → ZMod N) => jetAtPoint denom W q (point (.ofAdd x)) u
    (∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ (r : R₀) (w : BoundedFrequency d m),
      ∃ L E : Matrix A₀ A₀ ℂ, (productJet J (fun x : G => a (r,w) x.toAdd)).map τ =
        frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
          (fun t => M t.1) J r w + L + E ∧
        L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ Δ) ∧
    ∀ (r : R₀) (w : BoundedFrequency d m),
      ∃ (pol : (Fin d → ℕ) → MvPolynomial (T × P) K)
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
  intro a
  let f := fun (r : R₀) (w : BoundedFrequency d m) =>
    conjugatePolynomial (τ.comp (algebraMap K F)) (q (r,w)) b
  have hcj (r : R₀) (w : BoundedFrequency d m) :=
    hpRetainedChart τ denom W q (r,w) point b (symbolDirections (M r.1))
      (hD _) hB hz (ha _) hm hη hρ hδ hu hl hc hcut cost hd hC (hdir r.1)
      (fun x hx hx' => ⟨(hgrid x hx hx').1,(hgrid x hx hx').2 r.1⟩)
  constructor
  · refine hpLeftApprox M τ ζ hζ a (fun _ _ => bad) f hΔ hρ hV hv herr (fun _ _ => hbad) ?_
    intro r w x hx
    have hg := (hz (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) (by linarith [hdist x hx])).1
    have hb := (polyBall (τ.comp (algebraMap K F)) (q (r,w)) b (hD _) hB
      hg (hz (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) (by linarith [hdist x hx])).2).1
    exact ⟨hb,hsmall r w x hx,(hcj r w).2.2 x (hgood x hx) (hdist x hx)⟩
  · intro r w
    exact ⟨mixedJetPoly W q (r,w),bad,bad,Ω,η,H,bits,f r w,hcard,hcard,
      (hcj r w).1,hbits,hmass,hdist,hgood,(hcj r w).2⟩

#print axioms hpPointModel
end Q484.Height
