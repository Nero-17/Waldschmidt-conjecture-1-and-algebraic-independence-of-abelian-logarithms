import Q484.JointCrystal.ManyPairShiftDescend
import Q484.JointCrystal.ManyPairClassicalGrid
import Q484.JointCrystal.ManyPairActualClassical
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
theorem manyPairShiftActual {S : Type} [Fintype S] [DecidableEq S] {n d : ℕ}
    (dPhys b₀ : ℕ) (hdPhys : max (2*n+75) (b₀+3) ≤ dPhys)
    (h : Fin d ≃ Q484.CrystalFull.Letter S)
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
    (ii : L)
    (cc : ℕ) (hdc : d ≤ cc) (hn : 1 ≤ n) (hv₀ : 154 ≤ b₀)
    (exponent n₀ D₀ d₁ : ℕ) {Q₀ F₀ : ℝ} (hQ : 1 ≤ Q₀) (hF : 0 ≤ F₀)
    (he : 60*(dPhys+8) ≤ exponent) (ram : Finset ℕ) :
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
    (τ : F →ₐ[ℚ] ℂ) (hτ : τ.toRingHom = algebraMap F ℂ)
    (ζ : F) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod (m^(2*n)))) (hi : τ (algebraMap L F ii) = Complex.I)
    (h₂ :  ∀ i : Option S × Fin 2, τ (algebraMap L F (g₂ i.1)) = (E i).g₂)
    (event : (F ≃ₐ[L] F) → Prop)
    (β : ∀ i, killedBy (m^(2*n)) ((M i).A.pointsOver F) ≃+ ZMod (m^(2*n)) × ZMod (m^(2*n)))
    (φ : ∀ i, (M i).A.pointsOver F →+ Point (((fun a : Option S => markedShort (g₂ a) (g₃ a)) i).baseChange F))
    (inj : ∀ i, Function.Injective (φ i))
    (q : ∀ i, killedBy (m^(2*n)) (((fun a : Option S => markedShort (g₂ a) (g₃ a)) i).baseChange F).Point → killedBy (m^(2*n)) ((M i).A.pointsOver F))
    (hq : ∀ i p, φ i (q i p).val = p.val)
    (heqv : ∀ i (g : F ≃ₐ[L] F) y, φ i (g • y) = Point.map (W' := (fun a : Option S => markedShort (g₂ a) (g₃ a)) i) g.toAlgHom (φ i y))
    (u : ∀ i : Option S × Fin 2, ℂ →+ ((((fun a : Option S => markedShort (g₂ a) (g₃ a)) i.1).baseChange F).baseChange ℂ).Point)
    (aff : ∀ i t, (E i).S t ≠ 0 → ∃ h, u i t = Point.some ((E i).X t) ((E i).Y t / 2) h)
    (zeroes : ∀ i z, (E i).S z = 0 ↔ u i z = 0)
    (huC : ∀ i z, u i z = bettiPointCast (bettiComplexEq ((fun a : Option S => markedShort (g₂ a) (g₃ a)) i.1) F Ω) ((betti i.1).exp z))
    (compat : ∀ i z x y h, φ i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (M i).e ⁻¹ᵁ Q484.Projection.ProjectiveChart.U L 2,
        pivotRatios (M i).e 2 z hy = ![x,y,1])
    (ρC : ∀ i, (M i).A.pointsOver ℂ ≃+ Point ((((fun a : Option S => markedShort (g₂ a) (g₃ a)) i).baseChange F).baseChange ℂ))
    (hcast : ∀ i y, ρC i (restrictPoints (M i).A.variety (changeArrow (IsScalarTower.toAlgHom L F ℂ)) y) =
      complexPointEmbedding ((fun a : Option S => markedShort (g₂ a) (g₃ a)) i) F (φ i y))
    (hproj : ∀ (i : Option S × Fin 2) z, ρC i.1 ((R i.1).projC z) = u i z)
    (fw : complexBallApproximation F) ,
    ManyPairCanonicalData h u₀ v₀ (dPhys+8) exponent cc b₀ n₀ D₀ d₁ Q₀ F₀ (Unit × P (fun _ : Option S × Fin 2 => Empty)) m D S₀ ρ event τ ζ := by
  have hd : 0 < d := (Nat.zero_le _).trans_lt (h.symm (none,0,0)).isLt
  filter_upwards [manyPairShiftDescend (n:=n) dPhys b₀ hdPhys h u₀ v₀ hu hv betti E periods
    (fun i => (betti i.1).Λ) (fun i => (R i.1).quasi) hΛ hη sigma period_eq zeros hX dlmf compact
    (fun i => g₂ i.1) ii cc hn hv₀ exponent n₀ D₀ d₁ hQ hF he ram,
    manyPairActualClassical n d cc hn hd hdc M g₂ g₃ deg family] with m ready price
  intro nz F _ _ _ _ _ _ hdisc D S₀ ρ decode τ hτ ζ hζ hi h₂ event β φ inj q hq heqv u aff zeroes huC compat ρC hcast hproj fw
  refine ready F hdisc D S₀ ρ decode τ ζ hζ hi h₂ event ?_
  intro pts hpts hact
  let perm := fun g => (curveBoxTransport (manyNodeBoxMatrix (m^(2*n)) h (ρ g)).val (manyNodeBoxMatrix (m^(2*n)) h (ρ g)).isUnit).toEquiv
  have hB := manyPairVectorFamily_act M _ β φ inj q hq pts heqv perm hact
  have hval := manyPairClassicalGrid M g₂ g₃ β φ inj q hq pts heqv perm hact τ hτ h u₀ v₀ E u aff zeroes betti hpts huC R compat deg ρC hcast hproj hzeta hper hΛ hη
  obtain ⟨geo⟩ := price F β φ inj q hq pts compat fw
  have hpos := pow_nonneg (smoothR_pos m).le 132
  exact ⟨manyPairVectorFamily M _ β q pts,fun g y _ => hB g y,hval.1,
    _,_,_,hpos,⟨geo⟩,le_rfl,le_rfl,hpos,le_rfl⟩
#print axioms manyPairShiftActual
end Q484.JointCrystal
