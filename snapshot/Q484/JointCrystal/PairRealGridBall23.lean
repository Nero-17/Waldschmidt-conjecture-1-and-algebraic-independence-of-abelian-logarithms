import Q484.JointCrystal.PairRealGridJet23
import Q484.JointCrystal.PairRealJetBall23
import Q484.JointCrystal.PairRealJetInputN7
open Q484.FourierCut
namespace Q484.JointCrystal
open Q484.Smooth Q484.Arch Q484.Mixed Q484.Corners Q484.Upper Q484.Crystal Q484.General Q484.Stopping Q484.CompareFull MvPolynomial
open Q484.Height Q484.Geometry WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
open Q484.HeightFull Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart AlgebraicGeometry Q484.HeightGrid
attribute [local instance] sectionAlgebra weierstrassAction
set_option Elab.async false
set_option pp.universes false
set_option quotPrecheck false
set_option maxRecDepth 14000
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {S K F : Type} [Fintype S] [DecidableEq S] {d : ℕ} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [decF : DecidableEq F] {N : ℕ} [NeZero N]
    (models : Option S → ManyNodeVectorModel K) (k₂ g₃ : Option S → K)

variable
    (β : ∀ i, killedBy N ((models i).A.pointsOver F) ≃+ ZMod N × ZMod N)
    (φ : ∀ i, (models i).A.pointsOver F →+ Point (((fun a : Option S => markedShort (k₂ a) (g₃ a)) i).baseChange F))
    (inj : ∀ i, Function.Injective (φ i))
    (liftQ : ∀ i, killedBy N (((fun a : Option S => markedShort (k₂ a) (g₃ a)) i).baseChange F).Point → killedBy N ((models i).A.pointsOver F))
    (hq : ∀ i p, φ i (liftQ i p).val = p.val)
    (pts : (Fin d → ZMod N) → ManyNodePoints (fun a : Option S => markedShort (k₂ a) (g₃ a)) F N)

open Q484.Height.MarkedProjection Q484.Quant
include inj hq in
theorem pairRealGridBall23 [IsScalarTower ℚ K F] [Algebra F ℂ] [Algebra K ℂ] [IsScalarTower K F ℂ]
    (he : ∀ i (g : F ≃ₐ[K] F) y, φ i (g • y) = Point.map (W' := (fun a : Option S => markedShort (k₂ a) (g₃ a)) i) g.toAlgHom (φ i y))
    (τ : F →ₐ[ℚ] ℂ) (hτ : τ.toRingHom = algebraMap F ℂ)
    (h : Fin d ≃ Q484.CrystalFull.Letter S) (U₀ : Q484.CrystalFull.Frame ℂ) (V : S → Q484.CrystalFull.Frame ℂ)
    (C : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (u : ∀ i : Option S × Fin 2, ℂ →+ ((((fun a : Option S => markedShort (k₂ a) (g₃ a)) i.1).baseChange F).baseChange ℂ).Point)
    (aff : ∀ i t, (C i).S t ≠ 0 → ∃ h, u i t = Point.some ((C i).X t) ((C i).Y t / 2) h)
    (zeroes : ∀ i z, (C i).S z = 0 ↔ u i z = 0)
    {L : Type} [Field L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [Algebra L ℂ] [IsScalarTower F L ℂ] [DecidableEq L]
    (D : ∀ i, CurveBetti ((fun a : Option S => markedShort (k₂ a) (g₃ a)) i) L)
    (hP : ∀ y i j, Point.map (W' := (fun a : Option S => markedShort (k₂ a) (g₃ a)) i) (IsScalarTower.toAlgHom K F L) (pts y i j).val =
        (manyNodeDecode D N (y ∘ h.symm) i j).val)
    (hu : ∀ i z, u i z = bettiPointCast (bettiComplexEq ((fun a : Option S => markedShort (k₂ a) (g₃ a)) i.1) F L) ((D i.1).exp z))
    (R : ∀ i, MarkedArchClassical (models i).E (models i).e (models i).s (models i).c (k₂ i))
    (compat : ∀ i z x y h, φ i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (models i).e ⁻¹ᵁ Q484.Projection.ProjectiveChart.U K 2,
        pivotRatios (models i).e 2 z hy = ![x,y,1])
    (deg : ∀ i, (models i).E.degree = 1)
    (φC : ∀ i, (models i).A.pointsOver ℂ ≃+ Point ((((fun a : Option S => markedShort (k₂ a) (g₃ a)) i).baseChange F).baseChange ℂ))
    (hcast : ∀ i y, φC i (restrictPoints (models i).A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) y) =
      complexPointEmbedding ((fun a : Option S => markedShort (k₂ a) (g₃ a)) i) F (φ i y))
    (hproj : ∀ (i : Option S × Fin 2) z, φC i.1 ((R i.1).projC z) = u i z)
    (hζ : ∀ i, (C i).ζ = (R i.1).ζ)
    (hper : ∀ i, (D i).Λ = (R i).Λ)
    (hΛ : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I) * (i.1.elim U₀ V)⁻¹ 0 r =
      (D i.1).Λ (if r = 0 then (1,0) else (0,1)))
    (hη : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I) * (i.1.elim U₀ V)⁻¹ 1 r =
      (R i.1).quasi (if r = 0 then (1,0) else (0,1)))
    {m₀ J₀ : ℕ}
    (ρ : (F ≃ₐ[K] F) →* CoordinateAut (Q484.CrystalFull.Letter S) N)
    (a : Fin d → Frame (fun _ : Option S × Fin 2 => Empty) K)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    let A := manyPairForms h U₀ V
    let B := manyPairVectorFamily models (fun a : Option S => markedShort (k₂ a) (g₃ a)) β liftQ pts
    let g₂ := fun i : Option S × Fin 2 => k₂ i.1
    let π := fun g => (curveBoxTransport (manyNodeBoxMatrix N h (ρ g)).val
      (manyNodeBoxMatrix N h (ρ g)).isUnit).toEquiv
    ∀ (hp : ∀ g y i j, pts (π g y) i j = torsionTranslate N g (pts y i j))
      (h₂ : ∀ i, τ (algebraMap K F (g₂ i)) = (C i).g₂)
      (hx : ∀ l, A.x (symbolDirections M l) = τ (algebraMap K F (a l).scalar))
      (hz : ∀ i l, A.z i (symbolDirections M l) = τ (algebraMap K F ((a l).z i)))
      (ht : ∀ i l, A.t i (symbolDirections M l) = τ (algebraMap K F ((a l).t i))),
    (∀ g y, manyPairValid pts y → GridManyValues (orbitEmbedding τ g).toRingHom
      (manyPairValues pts B y) A C (fun j => (gridPoint (torsionEquiv d N (π g y)) j : ℂ))) ∧
    ∀ (q : BoundedFrequency d m₀ → MvPolynomial (Unit × P (fun _ : Option S × Fin 2 => Empty)) K)
      (g : F ≃ₐ[K] F) (badSet : Finset (Multiplicative (Fin d → ZMod N)))
      (Ω : Set (Fin d → ℝ)) (margin : ℝ) (cut H b degree w k : ℕ) (rad δ c₀ : ℝ),
      let x := fun y : Multiplicative (Fin d → ZMod N) => torsionEquiv d N (π g y.toAdd)
      let v := symbolDirections M
      let ψ := (orbitEmbedding τ g).toRingHom
      let coeff := fun (u : BoundedFrequency d m₀) (y : Multiplicative (Fin d → ZMod N)) =>
        jetAtPoint (denom (fun _ : Option S × Fin 2 => Empty))
          (fun i => frameManyW g₂ (fun _ => Empty.elim) (a i)) q
          (point (manyPairValid pts y.toAdd) (manyPairValues pts B y.toAdd)) u
      let U := fun u => productJet J₀ (coeff u)
      (∀ y ∉ badSet, manyPairValid pts y.toAdd) →
      (∀ y ∉ badSet, 3 * margin ≤ Metric.infDist (Q484.FourierCut.gridPoint (x y)) Ωᶜ) →
      (∀ u, (q u).totalDegree ≤ degree) →
      generatorBalls (A.manyChart C) Ω margin rad ((2:ℝ)^w) →
      (∀ u, (∑ j ∈ (q u).support, ‖τ (algebraMap K F ((q u).coeff j))‖) ≤ (2:ℝ)^k) →
      k + w * degree ≤ H →
      0 < rad → rad ≤ margin → 0 < δ →
      (∀ z ∈ Ω, ∀ i, δ ≤ z i ∧ z i ≤ 1 - δ) →
      0 < cut → 1 ≤ c₀ → 24 * ((b:ℝ) / rad) ≤ cut →
      (2:ℝ)^H * (c₀ * (2 * cut))^J₀ * (4 * (cut:ℝ) + 1)^d ≤ 2^b →
      J₀ + d < b → 2 * Real.pi ≤ c₀ →
      (∀ i, (∑ j, ‖symbolDirections M i j‖) * (2 * Real.pi) ≤ c₀) →
      ∀ u : BoundedFrequency d m₀,
        ∃ (c : Multiplicative (Fin d → ZMod N) → (Fin d → ℕ) → F) (f : (Fin d → ℂ) → ℂ),
          U u = shiftedJet (jetIndices d J₀) (globalJetOrder (Multiplicative (Fin d → ZMod N)) d J₀) 1 c ∧
          retainedJets Ω margin cut H b J₀ v f ∧
          ∀ y ∉ badSet, ∀ n : Fin d → ℕ, (∑ i, n i) ≤ J₀ →
            ψ (c y n) = holoMultiDeriv v n f (fun i => (Q484.FourierCut.gridPoint (x y) i : ℂ)) /
              ∏ i, ((n i).factorial : ℂ) := by
  intro A B g₂ π hp h₂ hx hz ht
  have jets := pairRealGridJet23 (m₀ := m₀) (J₀ := J₀) models k₂ g₃ β φ inj liftQ hq pts he τ hτ h U₀ V C u aff zeroes
    D hP hu R compat deg φC hcast hproj hζ hper hΛ hη ρ a M hp h₂ hx hz ht
  refine ⟨jets.1, ?_⟩
  intro q g badSet Ω margin cut H b degree w k rad δ c₀ x v ψ coeff U
  intro good dist hD balls mass budget hrad hr hδ inside hl ha window cost hd hC hdir
  refine jets.2 q g badSet Ω margin cut H b good ?_ ?_
  · intro y hy j
    have hm : 0 < margin := hrad.trans_le hr
    exact (balls _ (lt_of_lt_of_le (show margin < 3 * margin by linarith)
      (dist y hy))).1 j _ (Metric.mem_closedBall_self hrad.le)
  · exact pairRealJetBall23 τ A C M q hD balls mass budget hrad hr hδ inside hl ha window cost hd hC hdir g

#print axioms pairRealGridBall23
end
end Q484.JointCrystal