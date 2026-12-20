import Q484.HeightComplex.RetainedChart
import Q484.HeightFull.ReceiveSignedSite
import Q484.HeightFull.OrbitGridBox
namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.Upper Q484.HeightGrid Q484.Crystal Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
variable {T P K F U : Type} [Fintype T] [Fintype P] [Field K] [Field F] [Algebra K F]
    {d N J ℓ H bits D : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem chosenRetainedRow (τ : F →+* ℂ) (denom : T → P)
    (W : Fin d → T × P → MvPolynomial (T × P) K)
    (q : U → MvPolynomial (T × P) K) (u : U) (point : G → T → P → F)
    (b : (Fin d → ℂ) → T × P → ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    {Ω : Set (Fin d → ℝ)} {η ρ δ A B C : ℝ}
    (hD : (q u).totalDegree ≤ D) (hB : 1 ≤ B) (hz : generatorBalls b Ω η ρ B)
    (ha : ∀ e, ‖(τ.comp (algebraMap K F)) ((q u).coeff e)‖ ≤ Real.exp A)
    (hm : (((D:ℝ)+1)^Fintype.card (T × P) * Real.exp A) * B^D ≤ (2:ℝ)^H)
    (hη : 0 < η) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hu : ∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ)
    (hl : 0 < ℓ) (hc : 1 ≤ C) (hcut : 8 * ((bits : ℝ) / ρ + 2 * bits / η) ≤ ℓ)
    (cost : (2 : ℝ) ^ H * (C * (2 * ℓ)) ^ J * (4 * (ℓ : ℝ) + 1) ^ d ≤ 2 ^ bits)
    (hd : J + d < bits) (hC : 2 * Real.pi ≤ C)
    (hdir : ∀ i, (∑ j, ‖symbolDirections M i j‖) * (2 * Real.pi) ≤ C)
    (hgrid : ∀ x, (∀ t, point x t (denom t) ≠ 0) →
      3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ωᶜ →
      let p := fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)
      (∀ j : T × P, τ (point x j.1 j.2 / point x j.1 (denom j.1)) = b p j) ∧
      ∀ (z : Fin d → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
        HasDerivAt (fun a : ℂ => b (p + ∑ i, (a • z) i • symbolDirections M i) j)
          (∑ i, z i * eval (b (p + ∑ l, (t • z) l • symbolDirections M l))
            (MvPolynomial.map (τ.comp (algebraMap K F)) (W i j))) t) 
    {I J₀ Vars : Type} [Fintype (Col I J₀)] [DecidableEq (Col I J₀)]
    (e : Fin d ≃ Col I J₀) (act : CoordinateAut (Col I J₀) N)
    (row col : J₀ → I) (scale : ℕ) (labels : Vars → Option (MarkIndex I J₀))
    {L : ℕ} (x : MarkParam I J₀ → Fin L)
    (a : G → (Fin d → ℕ) → MvPolynomial Vars F)
    {m R : ℕ} {ε W₀ : ℝ} (chart cut : Finset G)
    (hc₀ : chart.card * R^40 ≤ Fintype.card G) (ht : cut.card * R^40 ≤ Fintype.card G)
    (hε : (Fintype.card (JetIndex d J × G):ℝ)*(1/2:ℝ)^bits ≤ ε)
    (hW : (2*(m:ℝ)^2+1)^d * 2^H ≤ W₀)
    (htube : ∀ y ∉ cut, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint y.toAdd)) Ωᶜ)
    (he : ∀ y ∉ chart, let z := Multiplicative.ofAdd (act (y.toAdd ∘ e.symm) ∘ e)
      (∀ t, point z t (denom t) ≠ 0) ∧
      ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
        eval (fun j => (signedSite row col scale labels x j : F)) (a y i) =
          orbitBaseJet denom (point z) (mixedJetPoly W q u i)) :
    ∃ (z : G → (Fin d → ℕ) → F) (chart cut : Finset G)
      (S : Set (Fin d → ℝ)) (η : ℝ) (H bits : ℕ) (p : (Fin d → ℂ) → ℂ),
    (productJet J a).map (eval (fun j => (signedSite row col scale labels x j : F))) =
      shiftedJet (jetIndices d J) (globalJetOrder G d J) 1 z ∧
    chart.card * R^40 ≤ Fintype.card G ∧ cut.card * R^40 ≤ Fintype.card G ∧
    retainedJets S η ℓ H bits J (symbolDirections M) p ∧
    (Fintype.card (JetIndex d J × G):ℝ)*(1/2:ℝ)^bits ≤ ε ∧
    (2*(m:ℝ)^2+1)^d * 2^H ≤ W₀ ∧
    (∀ y ∉ cut, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint y.toAdd)) Sᶜ) ∧
    ∀ y ∉ chart, let v := act (y.toAdd ∘ e.symm);
      3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint (v ∘ e))) Sᶜ →
      ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
        τ (z y i) = holoMultiDeriv (symbolDirections M) i p
          (fun j => (Q484.FourierCut.gridPoint (residuePoint (v ∘ e)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ) := by
  obtain ⟨hret,halg,hder⟩ := hpRetainedChart (J := J) (H := H) (bits := bits) τ denom W q u point b (symbolDirections M)
    hD hB hz ha hm hη hρ hδ hu hl hc hcut cost hd hC hdir hgrid
  refine ⟨fun y i => eval (fun j => (signedSite row col scale labels x j : F)) (a y i),
    chart,cut,Ω,η,H,bits,_,?_,hc₀,ht,hret,hε,hW,htube,?_⟩
  · ext i j
    simp only [Matrix.map_apply, productJet, shiftedJet, Matrix.of_apply]
    split
    · rfl
    · exact map_zero _
  · intro y hy v hv i hi
    obtain ⟨hn,heq⟩ := he y hy
    exact (congrArg τ ((heq i hi).trans (halg _ hn i hi).symm)).trans (hder _ hn hv i hi)


#print axioms chosenRetainedRow
end Q484.Height


