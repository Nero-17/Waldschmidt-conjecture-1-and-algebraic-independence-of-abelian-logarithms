import Q484.SingleCrystal.ChainNodeArchGridsEmbed
import Q484.HeightFull.MarkedArchChange
import Q484.HeightFull.MarkedArchSigmaTarget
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


variable {J : Type} (R : M.E.points) (q : J → M.A.points) (hq : ∀ k, q k ≠ 0)
def archAnchor : (M.archSource D).Anchor J :=
  let v := (D.lift (restrictPoints M.E.total (fieldPointArrow K ℂ) R)).choose
  ⟨v.1,v.2,fun k => (D.onto (restrictPoints M.A.variety (fieldPointArrow K ℂ) (q k))).choose,
    fun _ => (D.onto (restrictPoints M.A.variety (fieldPointArrow K ℂ) (M.E.project _ R))).choose,
    fun k h => (map_ne_zero_iff _ (fieldPoints_injective K ℂ M.A.variety)).mpr (hq k)
      ((D.onto _).choose_spec.symm.trans ((D.hz _).mp h))⟩

variable {F : Type} [Field F] [NumberField F] [Algebra K F]
    (g₃ : K) (φ : M.A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (deg : M.E.degree = 1) (τ : F →ₐ[K] ℂ)


include inj compat deg hq in
theorem archAnchor_spec :
    let e := M.archEmbed D g₃ φ inj compat deg τ
    let a := M.archAnchor D R q hq
    (∀ k, e.emb (M.E.project _ (restrictPoints M.E.total (fieldPointArrow K F) R)) =
       D.projC (a.z k)) ∧
    (∀ k, e.emb (restrictPoints M.A.variety (fieldPointArrow K F) (q k)) = D.projC (a.w k)) ∧
    e.mapV (restrictPoints M.E.total (fieldPointArrow K F) R) = D.expV (a.Z,a.W) := by
  intro e a
  refine ⟨fun k => ?_,fun k => ?_,?_⟩
  · have he : M.E.project _ (restrictPoints M.E.total (fieldPointArrow K F) R) =
        restrictPoints M.A.variety (fieldPointArrow K F) (M.E.project _ R) :=
      congrArg Additive.ofMul (Category.assoc (fieldPointArrow K F) R.toMul M.E.projection)
    rw [he]
    exact (markedArchIncl M.A.variety τ (M.E.project _ R)).trans (D.onto _).choose_spec.symm
  · exact (markedArchIncl M.A.variety τ (q k)).trans (D.onto _).choose_spec.symm
  · exact (markedArchIncl M.E.total τ R).trans (D.lift _).choose_spec.symm

#print axioms archAnchor_spec
end
end Q484.JointCrystal.ManyNodeVectorModel
