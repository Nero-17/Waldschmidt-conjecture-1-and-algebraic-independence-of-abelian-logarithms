import Q484.HeightFull.RankStopSectionWindowAt
import Q484.HeightFull.RankStopTowerGroundMul
open CategoryTheory Q484.Readout
namespace Q484.JointCrystal
open Q484.Height.SigmaPeriods Q484.Height Q484.HeightFull Q484.Crystal Q484.Height.MarkedProjection
open Q484.Local Q484.Division WeierstrassCurve.Affine NumberField Finset IsDedekindDomain
open Q484.Upper Q484.AddChange Q484.Height.ComplexFactor
open scoped Classical NumberField
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] {d : ℕ}
local notation "WindowLabels" => (upperMarks (I:=I))
local notation "NoLabels" => (fun _ : Fin 2 => Empty)
local notation "Blk" => CurveBoxBlock I
local notation "Idx" => I ⊕ (Bool × Fin 2)


open Q484.Height.MarkedUnit Real
attribute [local instance] modeLabelsFintype


open Q484.HeightGrid Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Projection.ProjectiveChart
open AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 50000
open Q484.Scales Filter
set_option maxHeartbeats 3500000
open Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
attribute [local instance] sectionAlgebra
theorem rankStopSectionWindowGround {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (L : Type) [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [IsAlgClosed L]
    (D₀ : WeierstrassCurve.Affine ℤ) (hD : D₀.Δ ≠ 0)
    (M₁ : ManyNodeVectorModel K) (deg : M₁.E.degree = 1)
    (marks : I → M₁.A.points) (mult : ℕ) (b : I → K)
    (ind : LinearIndependent ℤ (fun i => mult • marks i))
    (T₀ : ∀ i, WindowLabels i → Type) [∀ i k, AddCommGroup (T₀ i k)]
    (pr₀ : ∀ i k, T₀ i k →+ M₁.A.points) (κ₀ : ∀ i k, (pr₀ i k).ker ≃+ Additive Kˣ)
    (s₀ : ∀ i k, M₁.A.points → T₀ i k) (hs₀ : ∀ i k a, pr₀ i k (s₀ i k a) = a)
    (x₀ : ∀ i k, T₀ i k)
    (data : MarkedArchClassical M₁.E M₁.e M₁.s M₁.c (algebraMap ℚ K ((D₀.c₄ : ℚ)/12)))
    {D : Type} [Field D] [Algebra K D] [IsGalois K D] [DecidableEq D]
    [Algebra D ℂ] [IsScalarTower K D ℂ]
    (betti : CurveBetti (markedShort (algebraMap ℚ K ((D₀.c₄ : ℚ)/12)) (algebraMap ℚ K ((D₀.c₆ : ℚ)/216))) D)
    (hΛ : betti.Λ = data.Λ)
    (aff : ∀ z, data.S z ≠ 0 → ∃ he, betti.exp z = Point.some (data.X z) (data.Y z/2) he)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (family₁ : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M₁.E M₁.e M₁.s M₁.c (algebraMap ℚ K ((D₀.c₄ : ℚ)/12)))
    (b₁ : M₁.A.pointsOver D ≃+ Point ((markedShort (algebraMap ℚ K ((D₀.c₄ : ℚ)/12)) (algebraMap ℚ K ((D₀.c₆ : ℚ)/216))).baseChange D))
    (hb₁ : letI := weierstrassAction (markedShort (algebraMap ℚ K ((D₀.c₄ : ℚ)/12)) (algebraMap ℚ K ((D₀.c₆ : ℚ)/216))) D
           ∀ (g : D ≃ₐ[K] D) y, b₁ (g • y) = g • b₁ y)
    {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ Rvec : I → M₁.E.points,
      (∀ i, M₁.E.project _ (Rvec i) = mult • marks i) ∧
      (∀ {F : Type} [Field F] [Algebra K F] (τ : F →ₐ[K] ℂ)
        (Y : I → M₁.E.ambientPoints F),
        (∀ i, M₁.E.project _ (Y i) = restrictPoints M₁.A.variety (fieldPointArrow K F) (marks i)) →
        (∀ i, rankArchTorusSectionBeta M₁.E M₁.e M₁.s M₁.c M₁.k (Y i) = algebraMap K F (b i)) →
        ∀ i, mult • Y i = restrictPoints M₁.E.total (fieldPointArrow K F) (Rvec i)) ∧
    ∃ Csample : ℝ, 0 ≤ Csample ∧ ∀ᶠ stage in atTop,
      rankStopSectionWindowAt (d:=d) L (algebraMap ℚ K ((D₀.c₄ : ℚ)/12)) (algebraMap ℚ K ((D₀.c₆ : ℚ)/216)) M₁ Rvec marks T₀ pr₀ κ₀ s₀ x₀ data.S betti p b₁ (seq stage) r Csample := by
  obtain ⟨Rvec,hproject,hind,matchY⟩ := rankStopTowerGroundMul M₁.E M₁.e M₁.s M₁.c (algebraMap ℚ K ((D₀.c₄ : ℚ)/12)) data M₁.k
    deg M₁.hc M₁.hs marks mult b ind
  refine ⟨Rvec,hproject,matchY,?_⟩
  let M := D₀.map (Int.castRingHom K)
  letI : M.IsElliptic := by
    constructor
    simp only [M, WeierstrassCurve.Affine.map, WeierstrassCurve.map_Δ, Int.coe_castRingHom, isUnit_iff_ne_zero]
    exact_mod_cast hD
  have eq₂ : (algebraMap ℚ K ((D₀.c₄ : ℚ)/12)) = M.c₄ / 12 := by unfold M; rw [WeierstrassCurve.map_c₄]; simp
  have eq₃ : (algebraMap ℚ K ((D₀.c₆ : ℚ)/216)) = M.c₆ / 216 := by unfold M; rw [WeierstrassCurve.map_c₆]; simp
  have bound (a : ℤ) : ‖algebraMap K L (Int.castRingHom K a)‖ ≤ 1 := by
    rw [Int.coe_castRingHom,map_intCast]
    exact IsUltrametricDist.norm_intCast_le_one L a
  have hpn : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] L) p,norm_algebraMap',Padic.norm_p]
  have exactness (z) : betti.exp z = 0 ↔ ∃ a, data.Λ a = z := by rw [betti.exactness,hΛ]
  have zeros (z) : data.S z = 0 ↔ betti.exp z = 0 :=
    (data.hz z).trans ((data.exactness z).trans (exactness z).symm)
  exact rankStopSectionWindowAtEventually (d:=d) L M
    ⟨bound D₀.a₁,bound D₀.a₂,bound D₀.a₃,bound D₀.a₄,bound D₀.a₆⟩
    (algebraMap ℚ K ((D₀.c₄ : ℚ)/12)) (algebraMap ℚ K ((D₀.c₆ : ℚ)/216)) eq₂ eq₃ M₁ Rvec marks mult hproject hind T₀ pr₀ κ₀ s₀ hs₀ x₀
    data.disc betti aff data.h exactness zeros data.ode p hpn family₁ b₁ hb₁ scale hr
#print axioms rankStopSectionWindowGround
end Q484.JointCrystal

