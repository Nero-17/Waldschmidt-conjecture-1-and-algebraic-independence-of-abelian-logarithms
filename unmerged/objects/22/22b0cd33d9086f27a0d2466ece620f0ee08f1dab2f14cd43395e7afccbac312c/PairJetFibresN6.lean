import Q484.JointCrystal.PairJetConjugateN6
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open Q484.Smooth Q484.Arch Q484.Mixed Q484.Corners Q484.Upper Q484.Quant Q484.Crystal Q484.General Q484.Stopping
open scoped Classical
attribute [local instance] weierstrassAction
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem pairJetFibresN6 {S L F U : Type} [Fintype S] [DecidableEq S]
    [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F] [IsScalarTower ℚ L F]
    [FiniteDimensional L F] [IsGalois L F] [DecidableEq F] {d N : ℕ} [NeZero N]
    {W : Option S → WeierstrassCurve.Affine L}
    (h : Fin d ≃ Q484.CrystalFull.Letter S)
    (ρ : (F ≃ₐ[L] F) →* CoordinateAut (Q484.CrystalFull.Letter S) N)
    (g₂ : Option S × Fin 2 → L)
    (a : Fin d → Frame (fun _ : Option S × Fin 2 => Empty) L)
    :
    let res := fun (φ : F →ₐ[ℚ] ℂ) (x : L) => φ (algebraMap L F x)
    ∃ sectionMap : Set.range res → (F →ₐ[ℚ] ℂ), ∀ b : Set.range res,
    let τ := sectionMap b
    res τ = b.val ∧ ∀ (A : FrameForms (fun _ : Option S × Fin 2 => Empty) d)
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (M : Matrix (Fin d) (Fin d) ℂ)
    (h₂ : ∀ i, τ (algebraMap L F (g₂ i)) = (E i).g₂)
    (hx : ∀ l, A.x (symbolDirections M l) = τ (algebraMap L F (a l).scalar))
    (hz : ∀ i l, A.z i (symbolDirections M l) = τ (algebraMap L F ((a l).z i)))
    (ht : ∀ i l, A.t i (symbolDirections M l) = τ (algebraMap L F ((a l).t i)))
    (pts : (Fin d → ZMod N) → ManyNodePoints W F N)
    (B : (Fin d → ZMod N) → Option S × Fin 2 → F),
    let π := fun g => (curveBoxTransport (manyNodeBoxMatrix N h (ρ g)).val
      (manyNodeBoxMatrix N h (ρ g)).isUnit).toEquiv
    let grid := fun y => Q484.FourierCut.gridPoint (torsionEquiv d N y)
    ∀ (hp : ∀ g y i j, pts (π g y) i j = torsionTranslate N g (pts y i j))
      (hb : ∀ g, ∀ y, manyPairValid pts y → ∀ i, g (B y i) = B (π g y) i)
      (hv : ∀ y, manyPairValid pts y → GridManyValues τ.toRingHom (manyPairValues pts B y)
        A E (fun j => (grid y j : ℂ)))
      (φ : F →ₐ[ℚ] ℂ), res φ = b.val → ∃ g : F ≃ₐ[L] F, orbitEmbedding τ g = φ ∧ ∀ y : Fin d → ZMod N, manyPairValid pts y →
      let p := fun j => (grid (π g y) j : ℂ)
      ∀ (_ : ∀ j, AnalyticAt ℂ (fun z => A.manyChart E z j) p)
        (q : U → MvPolynomial (Unit × P (fun _ : Option S × Fin 2 => Empty)) L)
        (u : U) (k : Fin d → ℕ),
      φ.toRingHom (jetAtPoint (denom (fun _ : Option S × Fin 2 => Empty))
        (fun i => frameManyW g₂ (fun _ => Empty.elim) (a i)) q
        (point (manyPairValid pts y) (manyPairValues pts B y)) u k) =
        holoMultiDeriv (symbolDirections M) k
          (conjugatePolynomial (φ.toRingHom.comp (algebraMap L F))
            (q u) (A.manyChart E)) p / ∏ j, ((k j).factorial : ℂ) := by
  intro res
  refine ⟨fun b => Classical.choose b.property, ?_⟩
  intro b τ
  have htau : res τ = b.val := Classical.choose_spec b.property
  refine ⟨htau, ?_⟩
  intro A E M h₂ hx hz ht pts B π grid hp hb hv φ hφ
  exact pairJetConjugateN6 (U := U) h ρ τ g₂ a A E M h₂ hx hz ht pts B hp hb hv φ
    (fun x => congrFun (hφ.trans htau.symm) x)

#print axioms pairJetFibresN6
end Q484.JointCrystal
