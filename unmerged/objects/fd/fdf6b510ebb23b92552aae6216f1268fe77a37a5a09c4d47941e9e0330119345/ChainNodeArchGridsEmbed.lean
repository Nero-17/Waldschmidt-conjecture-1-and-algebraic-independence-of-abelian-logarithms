import Q484.SingleCrystal.ChainNodeArchGridsSource
import Q484.HeightFull.MarkedArchClassical
import Q484.HeightFull.MarkedArchAffine
import Q484.HeightFull.MarkedArchZeta
import Q484.HeightFull.MarkedArchPeriods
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
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (M : ManyNodeVectorModel K) {g₂ : K} (D : MarkedArchClassical M.E M.e M.s M.c g₂)

def archSource : ArchGridsSource :=
  let h := markedArchPeriods D.periods D.Λ D.eq D.projC D.onto D.exactness
  ⟨M.A.pointsOver ℂ,M.E.ambientPoints ℂ,D.projC,D.Λ,D.quasi,D.onto,h.1,D.exactness,D.periods,
   D.eq,h.2.1,D.expV,vectorLocalAtZero M.E M.e M.s,vectorPairMap M.E (algebraMap K ℂ) (fun _ => M.c),
   D.ζ,D.ch,D.vertical,D.periodV,D.proj,
   fun p hp => (D.disc.dz p trivial (mt (D.hz p).mp hp)).continuousAt,
   fun p hp => markedArchZeta D.disc D.h p ((D.hz p).mpr hp),
   h.2.2.choose,h.2.2.choose_spec.1,h.2.2.choose_spec.2,D.S,D.U₀,D.h,D.hU,fun z => (D.hz z).mp⟩

variable {F : Type} [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
    (g₃ : K) (φ : M.A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (deg : M.E.degree = 1) (τ : F →ₐ[K] ℂ)

def archEmbed : (M.archSource D).Embed M τ.toRingHom (fun y => markedX (φ y)) := by
  letI : Algebra F ℂ := τ.toRingHom.toAlgebra
  have ep : Epi (changeArrow τ).left := fieldSpecMap_epi F ℂ
  have hi := restrictPoints_injective M.A.variety (changeArrow τ)
  refine ⟨restrictPoints M.A.variety (changeArrow τ),hi,?_,restrictPoints M.E.total (changeArrow τ),?_⟩
  · intro b z hb eq hs
    have hh := (markedArchAffineXY M.e g₂ g₃ φ inj compat τ D.projC D.X D.Y D.chart b z eq hb).1
    exact hh.trans ((eq_div_iff (pow_ne_zero 2 hs)).mpr (D.disc.coord z trivial hs).symm)
  · intro y hy
    have hn := (map_ne_zero_iff _ hi).mpr hy
    have hchart : (M.E.project _ y).toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2 := by
      cases eq : φ (M.E.project _ y) with
      | zero => exact False.elim (((map_ne_zero_iff φ inj).mpr hy) eq)
      | some x z h => exact (compat _ _ _ _ eq).choose
    have hc : (fun _ : Fin M.E.degree => M.c) ≠ 0 := fun e => M.hc (congrFun e M.k)
    exact vectorOrbitPoint M.E deg M.e M.s M.hs _ hc M.k τ y _ (M.value y)
      (congrArg Additive.ofMul (Category.assoc (changeArrow τ) y.toMul M.E.projection))
      hn hchart (by simp only [value,dif_pos hchart])

#print axioms archSource
#print axioms archEmbed
end
end Q484.JointCrystal.ManyNodeVectorModel
