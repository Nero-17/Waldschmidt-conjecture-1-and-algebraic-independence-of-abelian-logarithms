import Q484.JointCrystal.PurePairFrame
import Q484.JointCrystal.ManyPairGridAll
import Q484.JointCrystal.ManyPairPoints
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open Q484.Smooth Q484.Arch Q484.Mixed Q484.Corners Q484.Upper Q484.Quant Q484.Crystal Q484.General Q484.Stopping
open scoped Classical
attribute [local instance] weierstrassAction
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem pairJetActionN6 {S L F U : Type} [Fintype S] [DecidableEq S]
    [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F] [IsScalarTower ℚ L F]
    [DecidableEq F] {d N : ℕ} [NeZero N]
    {W : Option S → WeierstrassCurve.Affine L}
    (h : Fin d ≃ Q484.CrystalFull.Letter S)
    (ρ : (F ≃ₐ[L] F) →* CoordinateAut (Q484.CrystalFull.Letter S) N)
    (τ : F →ₐ[ℚ] ℂ) (g₂ : Option S × Fin 2 → L)
    (a : Fin d → Frame (fun _ : Option S × Fin 2 => Empty) L)
    (A : FrameForms (fun _ : Option S × Fin 2 => Empty) d)
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (M : Matrix (Fin d) (Fin d) ℂ)
    (h₂ : ∀ i, τ (algebraMap L F (g₂ i)) = (E i).g₂)
    (hx : ∀ l, A.x (symbolDirections M l) = τ (algebraMap L F (a l).scalar))
    (hz : ∀ i l, A.z i (symbolDirections M l) = τ (algebraMap L F ((a l).z i)))
    (ht : ∀ i l, A.t i (symbolDirections M l) = τ (algebraMap L F ((a l).t i)))
    (pts : (Fin d → ZMod N) → ManyNodePoints W F N)
    (B : (Fin d → ZMod N) → Option S × Fin 2 → F) :
    let π := fun g => (curveBoxTransport (manyNodeBoxMatrix N h (ρ g)).val
      (manyNodeBoxMatrix N h (ρ g)).isUnit).toEquiv
    let grid := fun y => Q484.FourierCut.gridPoint (torsionEquiv d N y)
    ∀ (hp : ∀ g y i j, pts (π g y) i j = torsionTranslate N g (pts y i j))
      (hb : ∀ g, ∀ y, manyPairValid pts y → ∀ i, g (B y i) = B (π g y) i)
      (hv : ∀ y, manyPairValid pts y → GridManyValues τ.toRingHom (manyPairValues pts B y)
        A E (fun j => (grid y j : ℂ)))
      (g : F ≃ₐ[L] F) (y : Fin d → ZMod N), manyPairValid pts y →
      let p := fun j => (grid (π g y) j : ℂ)
      ∀ (_ : ∀ j, AnalyticAt ℂ (fun z => A.manyChart E z j) p)
        (q : U → MvPolynomial (Unit × P (fun _ : Option S × Fin 2 => Empty)) L)
        (u : U) (k : Fin d → ℕ),
      (orbitEmbedding τ g).toRingHom (jetAtPoint (denom (fun _ : Option S × Fin 2 => Empty))
        (fun i => frameManyW g₂ (fun _ => Empty.elim) (a i)) q
        (point (manyPairValid pts y) (manyPairValues pts B y)) u k) =
        holoMultiDeriv (symbolDirections M) k
          (conjugatePolynomial ((orbitEmbedding τ g).toRingHom.comp (algebraMap L F))
            (q u) (A.manyChart E)) p / ∏ j, ((k j).factorial : ℂ) := by
  intro π grid hp hb hv g y hy p ha q u k
  have hg (b : L) : (orbitEmbedding τ g).toRingHom (algebraMap L F b) = τ (algebraMap L F b) :=
    congrArg τ (g.commutes b)
  exact pureFrameJet (orbitEmbedding τ g).toRingHom g₂ (fun _ => Empty.elim) a A E M
    (by simpa only [hg] using h₂) (fun _ j => nomatch j)
    (by simpa only [hg] using hx) (by simpa only [hg] using hz)
    (by simpa only [hg] using ht) (fun _ j => nomatch j) p _ hy _
    (manyPairGridAll pts B τ A E π grid hp hb hv g y hy) ha q u k

#print axioms pairJetActionN6
end Q484.JointCrystal


