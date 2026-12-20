import Q484.JointCrystal.ManyPairShiftBasis
open Filter Q484.Division
open Q484.CrystalFull Q484.Crystal Q484.Height
attribute [local instance] weierstrassAction
open Q484.PositiveSection Q484.ChartPhysical Q484.Scales Q484.CompareFull Q484.MovingCompare Q484.QuantTheta
namespace Q484.JointCrystal
open Q484.Height.ComplexFactor
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open Q484.General Q484.Stopping Q484.Corners Q484.Upper Q484.Quant Q484.Mixed Q484.Smooth Q484.Arch
open Q484.Geometry WeierstrassCurve.Affine Q484.AddSection Q484.AddGraph Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart AlgebraicGeometry Q484.HeightGrid
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
def ManyPairRealField {S L Ω : Type} [Fintype S] [DecidableEq S]
    [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [DecidableEq Ω]
    [Algebra Ω ℂ] [IsGalois L Ω]
    {W : Option S → WeierstrassCurve.Affine L}
    (betti : ∀ i, CurveBetti (W i) Ω)
    (u₀ : Q484.CrystalFull.Frame ℂ) (v₀ : S → Q484.CrystalFull.Frame ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ {d : ℕ} (h : Fin d ≃ Q484.CrystalFull.Letter S),
    ∀ ram : Finset ℕ,
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^(2*n))]
    (F : IntermediateField L Ω) [NumberField F] [IsScalarTower ℚ L F] [DecidableEq F]
    [FiniteDimensional L F] [IsGalois L F] [Fintype (F ≃ₐ[L] F)]
    (hdisc : (Module.finrank ℚ F : ℝ) + rootDiscr F ≤
      divisionBoundConstant L ram * ((m^(2*n):ℕ):ℝ) ^ (1 + 4 * (Fintype.card S + 1) + 1))
    (D : ℕ)
    (S₀ : AddSubgroup ((Fin (2*n) → Q484.CrystalFull.Letter S) → ZMod (m^(2*n))))
    (ρ : (F ≃ₐ[L] F) →* CoordinateAut (Q484.CrystalFull.Letter S) (m^(2*n)))
    (decode : ∀ (g : Ω ≃ₐ[L] Ω) x i t, manyNodeDecode betti (m^(2*n)) (ρ (g.restrictNormal F) x) i t =
      torsionTranslate (m^(2*n)) g (manyNodeDecode betti (m^(2*n)) x i t))
    (ii : L) (hi : ((algebraMap Ω ℂ).comp F.val.toRingHom).toRatAlgHom (algebraMap L F ii) = Complex.I)
    (ζ : F) (hζ : ((algebraMap Ω ℂ).comp F.val.toRingHom).toRatAlgHom ζ = ZMod.stdAddChar (1 : ZMod (m^(2*n))))
    (event : (F ≃ₐ[L] F) → Prop),
    ManyPairCanonicalData h u₀ v₀ (max (2*n+75) (154+3) + 8)
      (60*(max (2*n+75) (154+3) + 8)) d 154 1 1 1 1 0
      (Unit × P (fun _ : Option S × Fin 2 => Empty)) m D S₀ ρ event
      ((algebraMap Ω ℂ).comp F.val.toRingHom).toRatAlgHom ζ

theorem manyPairRealField {S : Type} [Fintype S] [DecidableEq S]
    (u₀ : Q484.CrystalFull.Frame ℂ) (v₀ : S → Q484.CrystalFull.Frame ℂ)
    (hu : u₀.det ≠ 0) (hv : ∀ i, (v₀ i).det ≠ 0)
    {L Ω : Type} [Field L] [NumberField L] [Field Ω] [Algebra L Ω] [DecidableEq Ω]
    [Algebra Ω ℂ] [IsGalois L Ω]
    [Algebra L ℂ] [IsScalarTower L Ω ℂ]
    (M : Option S → ManyNodeVectorModel L) (g₂ g₃ : Option S → L)
    [∀ i, (markedShort (g₂ i) (g₃ i)).IsElliptic]
    (deg : ∀ i, (M i).E.degree = 1)
    (family : ∀ i (σ : L →ₐ[ℚ] ℂ), letI := σ.toRingHom.toAlgebra; MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ i))
    (R : ∀ i, MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ i))
    (betti : ∀ i, CurveBetti (markedShort (g₂ i) (g₃ i)) Ω)
    (hper : ∀ i, (betti i).Λ = (R i).Λ)
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (periods : Option S × Fin 2 → FW.Periods)
    (hzeta : ∀ i, (E i).ζ = (R i.1).ζ)
    (hΛ : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I : ℂ) * (i.1.elim u₀ v₀)⁻¹ 0 r =
      (betti i.1).Λ (if r = 0 then (1,0) else (0,1)))
    (hη : ∀ (i : Option S × Fin 2) (r : Fin 2), (2*Real.pi*Complex.I : ℂ) * (i.1.elim u₀ v₀)⁻¹ 1 r =
      (R i.1).quasi (if r = 0 then (1,0) else (0,1)))
    (sigma : ∀ i, SigmaPeriods (E i).S (betti i.1).Λ (R i.1).quasi)
    (period_eq : ∀ i k, (betti i.1).Λ k = FW.period (periods i) k)
    (zeros : ∀ i z, (E i).S z = 0 → ∃ k, z = FW.period (periods i) k)
    (hX : ∀ i, (E i).X = FW.wp (periods i))
    (dlmf : Q484.HeightFull.MarkedArchClassical.DlmfZetaPrime)
    (compact : ∀ i, FW.RainerCompact (periods i))
    (hbase : ∀ i : Option S × Fin 2, algebraMap Ω ℂ (algebraMap L Ω (g₂ i.1)) = (E i).g₂)
    (fw : ∀ (F : IntermediateField L Ω) [NumberField F], complexBallApproximation F)
    (models : ∀ (F : IntermediateField L Ω) [NumberField F] [DecidableEq F]
      [FiniteDimensional L F] [IsGalois L F],
    ∃ (φ : ∀ i, (M i).A.pointsOver F →+ Point ((markedShort (g₂ i) (g₃ i)).baseChange F))
      (u : ∀ i : Option S × Fin 2, ℂ →+ (((markedShort (g₂ i.1) (g₃ i.1)).baseChange F).baseChange ℂ).Point)
      (ρC : ∀ i, (M i).A.pointsOver ℂ ≃+ Point (((markedShort (g₂ i) (g₃ i)).baseChange F).baseChange ℂ)),
      (∀ i, Function.Injective (φ i)) ∧
      (∀ i, Function.Surjective (φ i)) ∧
      (∀ i (g : F ≃ₐ[L] F) y, φ i (g • y) = Point.map (W' := (fun a : Option S => markedShort (g₂ a) (g₃ a)) i) g.toAlgHom (φ i y)) ∧
      (∀ i t, (E i).S t ≠ 0 → ∃ h, u i t = Point.some ((E i).X t) ((E i).Y t / 2) h) ∧
      (∀ i z, (E i).S z = 0 ↔ u i z = 0) ∧
      (∀ i z, u i z = bettiPointCast (bettiComplexEq ((fun a : Option S => markedShort (g₂ a) (g₃ a)) i.1) F Ω) ((betti i.1).exp z)) ∧
      (∀ i z x y h, φ i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (M i).e ⁻¹ᵁ Q484.Projection.ProjectiveChart.U L 2,
        pivotRatios (M i).e 2 z hy = ![x,y,1]) ∧
      (∀ i y, ρC i (restrictPoints (M i).A.variety (changeArrow (IsScalarTower.toAlgHom L F ℂ)) y) =
      complexPointEmbedding ((fun a : Option S => markedShort (g₂ a) (g₃ a)) i) F (φ i y)) ∧
      (∀ (i : Option S × Fin 2) z, ρC i.1 ((R i.1).projC z) = u i z)) :
    ManyPairRealField betti u₀ v₀ := by
  intro n hn d h ram
  let r := max (2*n+75) (154+3)
  filter_upwards [manyPairShiftBasis (n:=n) r 154 le_rfl h u₀ v₀ hu hv M g₂ g₃ deg family R
    betti hper E periods hzeta hΛ hη sigma period_eq zeros hX dlmf compact hbase d le_rfl hn le_rfl
    (60*(r+8)) 1 1 1 (Q₀:=1) (F₀:=0) le_rfl le_rfl le_rfl ram] with m ready
  intro nz F _ _ _ _ _ _ hdisc D S₀ ρ decode ii hi ζ hζ event
  obtain ⟨φ,u,ρC,inj,surj,eqv,aff,zeroes,huC,compat,hcast,hproj⟩ := models F
  exact ready F hdisc D S₀ ρ decode ii hi ζ hζ event φ inj surj eqv u aff zeroes huC compat ρC hcast hproj (fw F)

#print axioms manyPairRealField
end Q484.JointCrystal
