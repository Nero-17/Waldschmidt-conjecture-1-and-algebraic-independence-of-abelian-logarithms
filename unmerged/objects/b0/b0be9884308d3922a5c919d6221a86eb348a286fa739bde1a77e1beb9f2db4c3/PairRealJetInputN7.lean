import Q484.JointCrystal.PairJetActionN6
import Q484.JointCrystal.PairRealJetsN7
import Q484.MixedFull.ProductJet
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open Q484.Smooth Q484.Arch Q484.Mixed Q484.Corners Q484.Upper Q484.Quant Q484.Crystal Q484.General Q484.Stopping
open scoped Classical
attribute [local instance] weierstrassAction
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open Q484.CompareFull

theorem pairRealJetInputN7 {S L F : Type} [Fintype S] [DecidableEq S]
    [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F] [IsScalarTower ℚ L F]
    [DecidableEq F] {d N m₀ J₀ : ℕ} [NeZero N]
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
      (q : BoundedFrequency d m₀ → MvPolynomial (Unit × P (fun _ : Option S × Fin 2 => Empty)) L)
      (g : F ≃ₐ[L] F) (badSet : Finset (Multiplicative (Fin d → ZMod N)))
      (Ω : Set (Fin d → ℝ)) (η : ℝ) (cut H b : ℕ),
      let x := fun y : Multiplicative (Fin d → ZMod N) => torsionEquiv d N (π g y.toAdd)
      let v := symbolDirections M
      let ψ := (orbitEmbedding τ g).toRingHom
      let coeff := fun (u : BoundedFrequency d m₀) (y : Multiplicative (Fin d → ZMod N)) =>
        jetAtPoint (denom (fun _ : Option S × Fin 2 => Empty))
          (fun i => frameManyW g₂ (fun _ => Empty.elim) (a i)) q
          (point (manyPairValid pts y.toAdd) (manyPairValues pts B y.toAdd)) u
      let U := fun u => productJet J₀ (coeff u)
      (∀ y ∉ badSet, manyPairValid pts y.toAdd) →
      (∀ y ∉ badSet, ∀ j, AnalyticAt ℂ (fun z => A.manyChart E z j)
        (fun i => (Q484.FourierCut.gridPoint (x y) i : ℂ))) →
      (∀ u, retainedJets Ω η cut H b J₀ v
        (conjugatePolynomial (ψ.comp (algebraMap L F)) (q u) (A.manyChart E))) →
      ∀ u : BoundedFrequency d m₀,
        ∃ (c : Multiplicative (Fin d → ZMod N) → (Fin d → ℕ) → F) (f : (Fin d → ℂ) → ℂ),
          U u = shiftedJet (jetIndices d J₀) (globalJetOrder (Multiplicative (Fin d → ZMod N)) d J₀) 1 c ∧
          retainedJets Ω η cut H b J₀ v f ∧
          ∀ y ∉ badSet, ∀ n : Fin d → ℕ, (∑ i, n i) ≤ J₀ →
            ψ (c y n) = holoMultiDeriv v n f (fun i => (Q484.FourierCut.gridPoint (x y) i : ℂ)) /
              ∏ i, ((n i).factorial : ℂ) := by
  intro π grid hp hb hv q g badSet Ω η cut H b x v ψ coeff U good analytic retained u
  refine ⟨coeff u,conjugatePolynomial (ψ.comp (algebraMap L F)) (q u) (A.manyChart E),
    rfl,retained u,?_⟩
  intro y hy n _
  exact pairJetActionN6 (U := BoundedFrequency d m₀) h ρ τ g₂ a A E M h₂ hx hz ht pts B
    hp hb hv g y.toAdd (good y hy) (analytic y hy) q u n

#print axioms pairRealJetInputN7
end Q484.JointCrystal
