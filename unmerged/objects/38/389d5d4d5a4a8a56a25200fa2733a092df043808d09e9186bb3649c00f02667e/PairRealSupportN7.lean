import Q484.JointCrystal.PairRealDecodeN7
import Q484.JointCrystal.PairBoxSupportN7
import Q484.JointCrystal.PairChartRootN7
open CategoryTheory AlgebraicGeometry Q484.Readout
namespace Q484.JointCrystal
open Q484.Height Q484.Height.SigmaPeriods Q484.Height.MarkedProjection Q484.Quant
open Q484.HeightFull Q484.Mixed MvPolynomial Q484.Geometry WeierstrassCurve.Affine
open Q484.Arch Q484.Smooth Q484.Crystal Q484.Upper Q484.General Q484.Stopping
open Q484.AddSection Q484.AddGraph Q484.MovingCompare
open Q484.Division Q484.AddChange Q484.Projection.ProjectiveChart
open scoped Classical CategoryTheory.MonObj
attribute [local instance] sectionAlgebra weierstrassAction
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
variable {S L Ω : Type} [Fintype S] [DecidableEq S] [Field L] [NumberField L]
    [Field Ω] [Algebra L Ω] [IsGalois L Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {d N : ℕ} [NeZero N]
local notation "Lab" => (fun _ : Option S × Fin 2 => Empty)

open Q484.CompareFull Q484.Readout Q484.Criterion Q484.Spectral Q484.Tensor Q484.Local
local notation "GG" => Multiplicative (Fin d → ZMod N)
theorem pairRealSupportN7
    (M : Option S → ManyNodeVectorModel L) (E : Option S → WeierstrassCurve.Affine L)
    (b : ∀ i, (M i).A.pointsOver Ω ≃+ Point ((E i).baseChange Ω))
    (hb : ∀ i (g : Ω ≃ₐ[L] Ω) z, b i (g • z) = g • b i z)
    (compat : ∀ i z x y h, b i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum Ω) ∈ (M i).e ⁻¹ᵁ U L 2,
        pivotRatios (M i).e 2 z hy = ![x,y,1])
    (betti : ∀ i, CurveBetti (E i) Ω)
    (F : IntermediateField L Ω) [Normal L F] [DecidableEq F] [NumberField F]
    (h : Fin d ≃ Q484.CrystalFull.Letter S)
    (ρ : (F ≃ₐ[L] F) →* CoordinateAut (Q484.CrystalFull.Letter S) N)
    (τ : F →ₐ[ℚ] ℂ)
    (decode : ∀ (g : Ω ≃ₐ[L] Ω) x i t, manyNodeDecode betti N (ρ (g.restrictNormal F) x) i t =
      torsionTranslate N g (manyNodeDecode betti N x i t)) :
    ∃ (β : ∀ i, killedBy N ((M i).A.pointsOver F) ≃+ ZMod N × ZMod N)
      (φ : ∀ i, (M i).A.pointsOver F →+ Point ((E i).baseChange F))
      (q : ∀ i, killedBy N ((E i).baseChange F).Point → killedBy N ((M i).A.pointsOver F))
      (Q : (Fin d → ZMod N) → ManyNodePoints E F N),
      (∀ i, Function.Injective (φ i)) ∧
      (∀ i p, φ i (q i p).val = p.val) ∧
      (∀ i y, Point.map (W' := E i) (IsScalarTower.toAlgHom L F Ω) (φ i y) =
        b i (towerPoints L F Ω (M i).A.variety y)) ∧
      (∀ i (g : F ≃ₐ[L] F) y, φ i (g • y) = Point.map (W' := E i) g.toAlgHom (φ i y)) ∧
      (∀ i z x y a, φ i z = .some x y a →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (M i).e ⁻¹ᵁ U L 2,
          pivotRatios (M i).e 2 z hy = ![x,y,1]) ∧
      (∀ i, Function.Surjective (φ i)) ∧
      (∀ y i j, Point.map (W' := E i) (IsScalarTower.toAlgHom L F Ω) (Q y i j).val =
        (manyNodeDecode betti N (y ∘ h.symm) i j).val) ∧
      ∀ {k m J bad : ℕ} {Copies : Type} [Fintype Copies]
        (W : Fin d → Unit × P Lab → MvPolynomial (Unit × P Lab) L)
        (polys : BoundedFrequency d m → MvPolynomial (Unit × P Lab) L),
      let B := manyPairVectorFamily M E β q Q
      let U : BoundedFrequency d m → Matrix (JetIndex d J × GG) (JetIndex d J × GG) F :=
        fun u => productJet J (fun z : Fin d → ZMod N => jetAtPoint (denom Lab) W polys
          (point (manyPairValid Q z) (manyPairValues Q B z)) u)
      let ψ := fun g : F ≃ₐ[L] F => (orbitEmbedding τ g).toRingHom
      let label : GG ≃ (Fin d → ZMod N) := ⟨Multiplicative.toAdd, Multiplicative.ofAdd,
        fun _ => rfl, fun _ => rfl⟩
      ∀ (ζ : Fˣ) (χ : GG → GG →* Fˣ)
        (_ : ∀ a y, χ a y = ζ ^ (dotProduct (label a) (label y)).val)
        (_ : (ζ : F) ^ N = 1) (_ : τ (ζ : F) = ZMod.stdAddChar (1 : ZMod N)) (V : Matrix (Fin d) (Fin d) ℂ) (ε : ℝ) (skipped : Finset GG),
      (∀ r u, ∃ A D : Matrix (JetIndex d J × GG) (JetIndex d J × GG) ℂ,
        (U u).map τ.toRingHom = frequencyIdeal τ.toRingHom (fun _ : Fin k × Copies => χ)
          (fun _ => label) (fun _ => label.bijective) (fun _ => V) J r u + A + D ∧
        A.rank ≤ bad ∧ (∀ i : JetIndex d J × GG, i.2 ∉ skipped → ∀ j, A i j = 0) ∧ ∀ i j, ‖D i j‖ ≤ ε) →
      ∀ (g : F ≃ₐ[L] F) (κ : (ZMod N)ˣ), ψ g (ζ : F) = ZMod.stdAddChar κ.val →
      let R := manyNodeBoxMatrix N h (ρ g)
      let phase := fun _ : Fin k × Copies => curveBoxDual R.val R.isUnit κ
      let hqG := fun _ : Fin k × Copies => curveBoxDual_bijective R.val R.isUnit κ
      ∀ r u, ∃ A D : Matrix (JetIndex d J × GG) (JetIndex d J × GG) ℂ,
        (U u).map (ψ g) = frequencyIdeal (ψ g) (fun _ => χ)
          phase hqG (fun _ => V) J r u + A + D ∧
        A.rank ≤ bad ∧ (∀ i : JetIndex d J × GG, i.2 ∉ skipped.map (pairOrbitPermN7 Multiplicative.toAdd R).symm.toEmbedding → ∀ j, A i j = 0) ∧ ∀ i j, ‖D i j‖ ≤ ε := by
  obtain ⟨β,φ,q,Q,inj,hq,cast,he,pivot,surj,hQ,tr⟩ :=
    pairRealDecodeN7 M E b hb compat betti F h ρ decode
  refine ⟨β,φ,q,Q,inj,hq,cast,he,pivot,surj,hQ,?_⟩
  intro k m J bad Copies _ W polys B U ψ label ζ χ hp root hstd V ε skipped split g κ hemb
  intro R phase hqG
  exact pairBoxSupportN7 (k := k) (β := Copies) τ g R ζ κ
    (pairChartRootN7 τ g (ζ : F) κ hstd hemb) χ hp root V U
    (fun u => tr g W polys J u) ε skipped split

#print axioms pairRealSupportN7
end Q484.JointCrystal
