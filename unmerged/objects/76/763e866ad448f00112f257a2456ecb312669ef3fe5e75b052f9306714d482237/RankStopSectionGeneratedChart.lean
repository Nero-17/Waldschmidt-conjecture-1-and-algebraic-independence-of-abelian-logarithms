import Q484.HeightFull.RankStopMassWindowCast
import Q484.HeightFull.RankStopMassWindow
import Q484.SingleCrystal.ChainRootAxisCast
namespace Q484.JointCrystal.ManyNodeVectorModel
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K F : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field F] [NumberField F]
    [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ]
    (M : ManyNodeVectorModel K) {g₂ : K} (D : MarkedArchClassical M.E M.e M.s M.c g₂)
    (g₃ : K) (φ : M.A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (deg : M.E.degree = 1)
set_option quotPrecheck false
local notation "W" => (markedShort g₂ g₃)
local notation "τ" => (IsScalarTower.toAlgHom K F ℂ)

open Q484.Height.MarkedProjection
open Q484.Height.ComplexFactor Q484.Upper Q484.Readout
open Q484.Crystal Q484.Mixed
attribute [local instance] modeLabelsFintype
include inj compat in
theorem rankStopSectionGeneratedChart {I : Type} [LinearOrder I] [Fintype I]
    (hζ : ∀ z, D.S z ≠ 0 → HasDerivAt D.ζ (-D.X z) z)
    (u : M.A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    (proj : ℂ →+ (markedShort (algebraMap K ℂ g₂) (algebraMap K ℂ g₃)).Point)
    (hproj : proj = (markedTransport (markedComplexCurve (F:=K) g₂ g₃)).toAddMonoidHom.comp
      (u.toAddMonoidHom.comp D.projC))
    (affine : ∀ z, D.S z ≠ 0 → ∃ h, proj z = .some (D.X z) (D.Y z/2) h)
    (zeros : ∀ z, D.S z = 0 ↔ proj z = 0)
    (lg : (markedShort g₂ g₃).Point → ℂ)
    (law : ∀ a, proj (lg a) = markedMapPoint (algebraMap K ℂ) g₂ g₃ a)
    (wp : D.X = FW.wp D.periods) (dlmf : MarkedArchClassical.DlmfZetaPrime) (compact : FW.RainerCompact D.periods)
    (P : I → (markedShort g₂ g₃).Point) (ind : LinearIndependent ℤ P)
    (nx : ∀ i, markedX (P i) ≠ 0) (ny : ∀ i, markedY (P i) ≠ 0)
    (imag : K) (hi : algebraMap K ℂ imag = Complex.I)
    {L : Type} [Field L] [CharZero L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [Algebra L ℂ] [IsScalarTower K L ℂ] [IsScalarTower F L ℂ] [DecidableEq L]
    (betti : CurveBetti W L)
    (hexp : betti.exp = (markedTransport (markedComplexCurve (F:=L) g₂ g₃)).symm.toAddMonoidHom.comp proj)
    (hΛ : betti.Λ = D.Λ)
    (b : M.A.pointsOver L ≃+ Point ((markedShort g₂ g₃).baseChange L))
    {N : ℕ} [NeZero N]
    (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (matchB : ∀ y, β y = betti.basis N (NeZero.ne _) (torsionProjection N
      (b.toAddMonoidHom.comp (towerPoints K F L M.A.variety)) y))
    (hφ : ∀ y, Point.map (W' := W) (IsScalarTower.toAlgHom K F L) (φ y) =
        b (towerPoints K F L M.A.variety y)) :
    let C := D.markedLogChart hζ proj lg law (fun i (j : upperMarks i) => P j.val)
      affine zeros (fun _ j => nx j.val) (fun _ j => ny j.val)
    let ρ := u.trans ((markedTransport (markedComplexCurve (F:=K) g₂ g₃)).trans
      (markedTransport (markedComplexCurve (F:=F) g₂ g₃)).symm)
    let Y := marks (fun i (j : upperMarks i) => markedY (P j.val))
    ∃ chart : ∀ i, WindowChart C D.periods D.Λ D.quasi i W F,
      (∀ y, ρ (restrictPoints M.A.variety (changeArrow τ) y) = complexPointEmbedding W F (φ y)) ∧
      C.ζ = D.ζ ∧ (∀ i x, (chart i).u x = ρ (D.projC x)) ∧
      algebraMap K ℂ imag = Complex.I ∧ algebraMap K ℂ g₂ = C.g₂ ∧
      (∀ i j, algebraMap K ℂ (Y i j) = C.Y (C.q i j)) ∧
      (∀ v : ℤ × ℤ, complexPointEmbedding W F (φ (β.symm (v.1,v.2)).val) = ρ (D.projC (D.Λ v / N))) ∧
      ρ.toAddMonoidHom.comp D.projC = (bettiPointCast (bettiComplexEq W F L)).toAddMonoidHom.comp betti.exp := by
  intro C ρ Y
  obtain ⟨chart,hu,hY⟩ := D.rankStopMassWindow hζ proj lg law (fun i (j : upperMarks i) => P j.val)
    affine zeros (fun _ j => nx j.val) (fun _ j => ny j.val) u hproj wp dlmf compact
    (fun i => ind.comp (fun j : upperMarks i => j.val) Subtype.val_injective) L F
  have eq := M.rankStopMassWindowExp (F:=F) D g₃ L u proj hproj betti hexp
  refine ⟨chart, M.rankStopMassWindowCast D g₃ φ inj compat rfl rfl rfl
    (chart (.inr (false,0))) ρ (hu _), rfl, hu, hi, rfl, hY, ?_, eq⟩
  intro v
  have hm := windowBettiPeriod W M.A.variety b betti β matchB φ hφ v
  rw [hΛ] at hm
  exact hm.trans (DFunLike.congr_fun eq.symm (D.Λ v / N))
#print axioms rankStopSectionGeneratedChart
end
end Q484.JointCrystal.ManyNodeVectorModel


