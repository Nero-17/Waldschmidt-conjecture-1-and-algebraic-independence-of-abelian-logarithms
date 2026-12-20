import Q484.JointCrystal.PairRealDecodeN7
import Q484.JointCrystal.PairWindowBudgetN7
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
theorem pairRealMatrixN7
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
        (_ : (ζ : F) ^ N = 1) (V : Matrix (Fin d) (Fin d) ℂ) (ε : ℝ),
      (∀ r u, ∃ A D : Matrix (JetIndex d J × GG) (JetIndex d J × GG) ℂ,
        (U u).map τ.toRingHom = frequencyIdeal τ.toRingHom (fun _ : Fin k × Copies => χ)
          (fun _ => label) (fun _ => label.bijective) (fun _ => V) J r u + A + D ∧
        A.rank ≤ bad ∧ ∀ i j, ‖D i j‖ ≤ ε) →
      ∀ (g : F ≃ₐ[L] F) (κ : (ZMod N)ˣ), g (ζ : F) = (ζ : F) ^ κ.val.val →
      let R := manyNodeBoxMatrix N h (ρ g)
      let phase := fun _ : Fin k × Copies => curveBoxDual R.val R.isUnit κ
      let hqG := fun _ : Fin k × Copies => curveBoxDual_bijective R.val R.isUnit κ
      ∀ r u, ∃ A D : Matrix (JetIndex d J × GG) (JetIndex d J × GG) ℂ,
        (U u).map (ψ g) = frequencyIdeal (ψ g) (fun _ => χ)
          phase hqG (fun _ => V) J r u + A + D ∧
        A.rank ≤ bad ∧ ∀ i j, ‖D i j‖ ≤ ε := by
  obtain ⟨β,φ,q,Q,inj,hq,cast,he,pivot,surj,hQ,tr⟩ :=
    pairRealDecodeN7 M E b hb compat betti F h ρ decode
  refine ⟨β,φ,q,Q,inj,hq,cast,he,pivot,surj,hQ,?_⟩
  intro k m J bad Copies _ W polys B U ψ label ζ χ hp root V ε split g κ hζ
  intro R phase hqG
  refine pairChartDualN7 τ g (pairOrbitPermN7 label R) ζ κ hζ χ label hp phase hqG
    root R (pairOrbitPermLabelN7 label R) ?_ V U (fun u => tr g W polys J u) ε split
  intro r a
  have eq : Matrix.vecMul (phase r a) R.val = κ.val • label a := by
    funext j
    exact curveBoxDual_matrix R.val R.isUnit κ a j
  have mul := congrArg (fun v => Matrix.vecMul v (↑(R⁻¹) : Matrix (Fin d) (Fin d) (ZMod N))) eq
  change Matrix.vecMul (Matrix.vecMul (phase r a) R.val) (↑(R⁻¹) : Matrix (Fin d) (Fin d) (ZMod N)) =
    Matrix.vecMul (κ.val • label a) (↑(R⁻¹) : Matrix (Fin d) (Fin d) (ZMod N)) at mul
  rw [Matrix.vecMul_vecMul, show R.val * (↑(R⁻¹) : Matrix (Fin d) (Fin d) (ZMod N)) = 1
    from R.val_inv, Matrix.vecMul_one, Matrix.smul_vecMul] at mul
  rw [Matrix.smul_mulVec, Matrix.mulVec_transpose]
  exact mul

#print axioms pairRealMatrixN7
end Q484.JointCrystal
