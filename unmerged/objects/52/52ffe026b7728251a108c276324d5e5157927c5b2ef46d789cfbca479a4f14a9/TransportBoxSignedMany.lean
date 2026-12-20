import Q484.JointCrystal.ManyNodeFrameSignedMany
import Q484.MixedFull.ProductJet
namespace Q484.JointCrystal
open Q484.Height Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open Q484.Height.MarkedProjection Q484.Height.ComplexFactor
variable {I K F U : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)] [Field K] [Field F] [Algebra K F]
    {d N : ℕ} [NeZero N]
local notation "G" => (Fin d → ZMod N)

theorem transportBoxSignedMany (τ : F →+* ℂ)
    (E₀ : I → EllipticChart J₀) (e : AnalyticIndex J₀ ≃ Fin d)
    (P₀ : Matrix (Fin d) (Fin d) ℂ) (s : Fin d → Bool) (M : Matrix (Fin d) (Fin d) ℂ)
    (hM : ∀ l, algebraicMatrix e (fun i j => (E₀ i).ζ ((E₀ i).q i j)) (fun i j => (E₀ i).q i j) P₀ s *ᵥ
      symbolDirections M l = flipLabel s (Pi.single l 1))
    (g₂ : I → K) (Y : ∀ i, J₀ i → K) (h₂ : ∀ i, τ (algebraMap K F (g₂ i)) = (E₀ i).g₂)
    (hY : ∀ i j, τ (algebraMap K F (Y i j)) = (E₀ i).Y ((E₀ i).q i j))
    (ok : G → Prop) (v : G → Values (F := F) J₀)
    (q : U → MvPolynomial (Unit × P J₀) K)
    (perm : Equiv.Perm G) {Ω : Set (Fin d → ℝ)} {η ρ B : ℝ}
    (hη : 0 < η) (hρ : 0 ≤ ρ) (u : U) (J deg : ℕ) (bound : ℝ)
    (hdeg : (q u).totalDegree ≤ deg) (hb : ∀ (ψ : K →+* ℂ) j, ‖ψ ((q u).coeff j)‖ ≤ bound) :
    let Z := periodForms e P₀ s

    let W := fun i => frameManyW g₂ Y (signedFrame (L := K) e s i)
    let pt := fun x => MarkedProjection.point (ok x) (v x)
    let grid := fun x => Q484.FourierCut.gridPoint (torsionEquiv d N (perm x))
    generatorBalls (Z.manyChart E₀) Ω η ρ B →
    (∀ x, ok x → GridManyValues τ (v x) Z E₀ (fun j => (grid x j : ℂ))) →
    ∃ (Q : MvPolynomial (Unit × P J₀) F) (coeff : G → (Fin d → ℕ) → F),
      productJet J (fun y => jetAtPoint (MarkedProjection.denom J₀) W q (pt y) u) =
        shiftedJet (jetIndices d J) (globalJetOrder G d J) 1 coeff ∧
      Q.totalDegree ≤ deg ∧ (∀ (ψ : F →+* ℂ) j, ‖ψ (Q.coeff j)‖ ≤ bound) ∧
      ∀ y, ok y → 3 * η ≤ Metric.infDist (grid y) Ωᶜ →
        ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
          τ (coeff y i) = holoMultiDeriv (symbolDirections M) i (conjugatePolynomial τ Q (Z.manyChart E₀))
            (fun j => (grid y j : ℂ)) / ∏ j, ((i j).factorial : ℂ) := by
  intro Z W pt grid hballs hval
  refine ⟨MvPolynomial.map (algebraMap K F) (q u),
    fun y => jetAtPoint (MarkedProjection.denom J₀) W q (pt y) u, rfl, ?_, ?_, ?_⟩
  · apply le_trans _ hdeg
    unfold MvPolynomial.totalDegree
    apply Finset.sup_mono
    intro j hj
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_map] at hj
    rw [MvPolynomial.mem_support_iff]
    exact fun he => hj (by rw [he,map_zero])
  · intro ψ j
    rw [MvPolynomial.coeff_map]
    exact hb (ψ.comp (algebraMap K F)) j
  intro y hy hd i _
  exact manyNodeFrameSignedMany τ E₀ e P₀ s M hM g₂ Y h₂ hY ok v q perm hη hρ hballs hval y hy hd u i
#print axioms transportBoxSignedMany
end Q484.JointCrystal


