import Q484.HeightFull.ActionKernelGroup
import Q484.JointCrystal.CurveFieldTorus
import Q484.Mixed.Laurent

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.JointCrystal Q484.Mixed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable (K : Type) [Field K]

/-- The algebra of the universal pair of units embeds into the rational
function field. Clearing the two inverse coordinates reduces injectivity
to that of the polynomial algebra in its fraction field. -/
theorem actionMilneGeneric :
    ∃ φ : torusRing K Bool →ₐ[K] FractionRing (MvPolynomial Bool K), Function.Injective φ := by
  let R := MvPolynomial Bool K
  let F := FractionRing (MvPolynomial Bool K)
  let z : Bool → Fˣ := fun i => Units.mk0 (algebraMap R F (MvPolynomial.X i)) (by
    exact (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (MvPolynomial.X_ne_zero i))
  let φ := torusPoint (K := K) z
  have he : φ.comp torusPolynomial = IsScalarTower.toAlgHom K R F := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,torusPolynomial_X]
    exact torusPoint_var (K := K) z (i,true)
  refine ⟨φ,(injective_iff_map_eq_zero _).mpr ?_⟩
  intro f hf
  obtain ⟨p,q,hq,h⟩ := laurent_clear f
  have hp : p = 0 := by
    apply IsFractionRing.injective R F
    change (IsScalarTower.toAlgHom K R F) p = algebraMap R F 0
    rw [← he, AlgHom.comp_apply, ← h,map_mul,hf,zero_mul,map_zero]
  rw [hp,map_zero] at h
  exact hq.mul_right_cancel (h.trans (zero_mul _).symm)

theorem actionMilneComult [GrpObj (schemeTorus K Unit)] (law : CurveFieldTorusLaw K) :
    actionKernelComult K := by
  let F := FractionRing (MvPolynomial Bool K)
  obtain ⟨φ,hφ⟩ := actionMilneGeneric K
  have inj : Function.Injective (fun p : algebraSpec K (torusRing K Bool) ⟶ schemeTorus K Unit =>
      algebraSpecPoint K (torusRing K Bool) F φ ≫ p) := by
    intro a b h
    obtain ⟨x,rfl⟩ := (schemeTorusPoints K (torusRing K Bool) Unit).surjective a
    obtain ⟨y,rfl⟩ := (schemeTorusPoints K (torusRing K Bool) Unit).surjective b
    dsimp only at h
    rw [schemeTorusPoints_natural,schemeTorusPoints_natural] at h
    have eq := (schemeTorusPoints K F Unit).injective h
    apply congrArg (schemeTorusPoints K (torusRing K Bool) Unit)
    funext i
    apply Units.ext
    exact hφ (congrArg Units.val (congrFun eq i))
  unfold actionKernelComult
  apply inj
  dsimp only
  rw [MonObj.comp_mul,schemeTorusPoints_natural,schemeTorusPoints_natural,schemeTorusPoints_natural]
  simp only [map_mul]
  exact law.mul F _ _

#print axioms actionMilneComult
end Q484.Height

