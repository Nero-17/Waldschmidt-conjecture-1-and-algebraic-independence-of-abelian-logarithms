import Q484.HeightComplex.PointManyGrid
import Q484.JointCrystal.ManyNodeSignedFrame
import Q484.JointCrystal.CurveBoxPhase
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

theorem manyNodeFrameSignedMany (τ : F →+* ℂ)
    (E₀ : I → EllipticChart J₀) (e : AnalyticIndex J₀ ≃ Fin d)
    (P₀ : Matrix (Fin d) (Fin d) ℂ) (s : Fin d → Bool) (M : Matrix (Fin d) (Fin d) ℂ)
    (hM : ∀ l, algebraicMatrix e (fun i j => (E₀ i).ζ ((E₀ i).q i j)) (fun i j => (E₀ i).q i j) P₀ s *ᵥ
      symbolDirections M l = flipLabel s (Pi.single l 1))
    (g₂ : I → K) (Y : ∀ i, J₀ i → K) (h₂ : ∀ i, τ (algebraMap K F (g₂ i)) = (E₀ i).g₂)
    (hY : ∀ i j, τ (algebraMap K F (Y i j)) = (E₀ i).Y ((E₀ i).q i j))
    (ok : G → Prop) (v : G → Values (F := F) J₀)
    (q : U → MvPolynomial (Unit × P J₀) K)
    (perm : Equiv.Perm G) {Ω : Set (Fin d → ℝ)} {η ρ B : ℝ}
    (hη : 0 < η) (hρ : 0 ≤ ρ) :
    let Z := periodForms e P₀ s
    let W := fun i => frameManyW g₂ Y (signedFrame (L := K) e s i)
    let pt := fun x => MarkedProjection.point (ok x) (v x)
    let grid := fun x => Q484.FourierCut.gridPoint (torsionEquiv d N (perm x))
    generatorBalls (Z.manyChart E₀) Ω η ρ B →
    (∀ x, ok x → GridManyValues τ (v x) Z E₀ (fun j => (grid x j : ℂ))) →
    ∀ x, ok x → 3 * η ≤ Metric.infDist (grid x) Ωᶜ →
      ∀ u i, τ (jetAtPoint (MarkedProjection.denom J₀) W q (pt x) u i) =
        holoMultiDeriv (symbolDirections M) i
          (conjugatePolynomial τ (MvPolynomial.map (algebraMap K F) (q u)) (Z.manyChart E₀))
          (fun j => (grid x j : ℂ)) / ∏ j, ((i j).factorial : ℂ) := by
  intro Z W pt grid hballs hval x hx hdist u i
  obtain ⟨hx',hz,ht,hg⟩ := signedFrameAxes e (fun i j => (E₀ i).ζ ((E₀ i).q i j)) (fun i j => (E₀ i).q i j) P₀ s
    (τ.comp (algebraMap K F)) M hM
  have hgrid := pointManyGrid τ g₂ Y (signedFrame (L := K) e s) Z E₀ (fun _ : Fin 1 => M) ok v
    grid Ω η h₂ hY (fun _ => hx') (fun _ => hz) (fun _ => ht) (fun _ => hg) hval
  have hv := (valid (ok x) (v x)).mpr hx
  obtain ⟨he,hd⟩ := hgrid x hv hdist
  have ha := (hballs (grid x) (by linarith)).1
  have jet := jetAtChart τ (MarkedProjection.denom J₀) W q (pt x) hv (Z.manyChart E₀)
    (symbolDirections M) _ he (fun j => ha j _ (Metric.mem_closedBall_self hρ)) (hd 0) u i
  have ee : conjugatePolynomial τ (MvPolynomial.map (algebraMap K F) (q u)) (Z.manyChart E₀) =
      conjugatePolynomial (τ.comp (algebraMap K F)) (q u) (Z.manyChart E₀) := by
    funext z
    simp only [conjugatePolynomial,MvPolynomial.map_map]
  rw [ee]
  exact jet

#print axioms manyNodeFrameSignedMany
end Q484.JointCrystal
