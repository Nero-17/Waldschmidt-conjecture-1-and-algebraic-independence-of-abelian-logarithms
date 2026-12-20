import Q484.HeightFull.ActionArchExp
import Q484.HeightFull.ActionArchCases
import Q484.HeightFull.ActionArchJinLaw
import Q484.HeightFull.ActionArchSigma
import Q484.HeightFull.VectorArchShort
import Q484.HeightFull.ActionJinElim
namespace Q484.HeightFull
open Q484.HeightFull Q484.JointCrystal WeierstrassCurve.Affine
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open Q484.Curve Q484.Main
open scoped CategoryTheory.MonObj Classical
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K] (g₂ g₃ : K)
variable [((markedShort g₂ g₃)).IsElliptic]
attribute [local instance] ActionJinModel.group ActionJinModel.comm
local notation "WC" => (((markedShort g₂ g₃).baseChange K).baseChange ℂ).toProjective

def ActionArchLaw
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) : Prop :=
  ∀ σ : K →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ
  ActionArchJinLaw jin WC

theorem actionArchInput
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (law : ActionArchLaw g₂ g₃ jin) (lattice : entry75LatticeExistence)
    (uniform : entry75ShortUniformization) (sigma : ActionArchSigma) :
    ∀ [GrpObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)] [IsCommMonObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)]
    [Smooth (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom] [GeometricallyConnected (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom],
    let A := vectorCubicAbelianClassical ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆ (vectorCubicConnected ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)
    let e : A.variety.left ⟶ space (Fin 3) K := vectorCubicEmbedding ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆
    ∀ (i : jin.X ≅ A.variety), IsMonHom i.hom → IsMonHom i.inv →
      i.hom.left ≫ e = jin.i →
      ∀ σ : K →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ;
        ∃ r : VectorArchInput (A:=A) e (markedShort g₂ g₃), ∀ z, r.S z ≠ 0 →
          HasDerivAt (fun w => deriv r.S w / r.S w)
            (-(⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP z) z := by
  intro grp comm sm conn A e i hi hinv hp σ
  letI := σ.toAlgebra
  letI := vectorArchShortElliptic g₂ g₃ σ
  have h₁ : (WC).a₁ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have h₂ : (WC).a₂ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have h₃ : (WC).a₃ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have add := actionArchJinLaw (A:=A) jin e i hp WC (law σ)
  obtain ⟨⟨a,b,ind⟩,exp,surj,kernel,aff⟩ := actionArchExp lattice uniform g₂ g₃
  obtain ⟨S,u,v,diff,one,norm,zeros,first,second,der⟩ := actionArchSigma sigma ⟨a,b,ind⟩
  exact ⟨{
    coord := fun x y P Q R hx hy hr => actionArchCases WC h₁ h₂ h₃ P Q R (add x y P Q R hx hy hr)
    exp := exp
    surj := surj
    a := a
    b := b
    u := u
    v := v
    hi := ind
    S := S
    diff := diff
    one := one
    norm := norm
    zeros := zeros
    first := first
    second := second
    kernel := kernel
    aff := aff },der⟩

#print axioms actionArchInput
end Q484.HeightFull
