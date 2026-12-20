import Q484.HeightFull.ActionJinElim

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Geometry.VectorExtension
open scoped CategoryTheory.MonObj
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [CharZero K] {a b : K} {A : AbelianVariety K}

/-- A representative with the vector kernel identified with that of F. -/
structure ActionFMRep (F : VectorExtension A) where
  extn : VectorExtension A
  basis : F.kernelCoordinates ≃ₗ[K] extn.kernelCoordinates

variable {F U : VectorExtension A}

def actionFMRel (P Q : ActionFMRep F) : Prop :=
  ∃ g : arrows P.extn Q.extn, ∀ x, arrowKernel g (P.basis x) = Q.basis x

def actionFMTarget (F : VectorExtension A) : ActionFMRep F :=
  ⟨F, LinearEquiv.refl K _⟩

/-- The universal property restricted to maps over the base and with
the same fixed target kernel. Only existence of the factor is needed. -/
def ActionFMPush (u : U.kernelCoordinates →ₗ[K] F.kernelCoordinates)
    (P : ActionFMRep F) : Prop :=
  ∃ q : arrows U P.extn, (∀ x, arrowKernel q x = P.basis (u x)) ∧
    ∀ (Q : ActionFMRep F) (f : arrows U Q.extn),
      (∀ x, arrowKernel f x = Q.basis (u x)) →
      ∃ g : arrows P.extn Q.extn, q.val ≫ g.val = f.val ∧
        ∀ y, arrowKernel g (P.basis y) = Q.basis y

/-- Fonseca–Matthes §2.1 after (4), with a one-dimensional vector
kernel and each target kernel trivialized. Surjectivity is expressed
by an isomorphism of extensions, injectivity by Yoneda classes. -/
def ActionJinFM (jin : ActionJinModel a b) : Prop :=
  ∀ (B : AbelianVariety K) (e : jin.X ≅ B.variety), IsMonHom e.hom → IsMonHom e.inv →
  ∃ E : VectorExtension B, E.degree = 1 ∧ ∀ D : VectorExtension B,
    ∃ P : (E.kernelCoordinates →ₗ[K] D.kernelCoordinates) → ActionFMRep D,
      (∀ u, ActionFMPush u (P u)) ∧
      (∃ u, ∃ g : arrows (P u).extn D, IsIso g.val ∧ ∀ x, arrowKernel g ((P u).basis x) = x) ∧
      Function.Injective (fun u => Quot.mk actionFMRel (P u))

private theorem actionFMKernel (f : arrows U F) (x : U.kernelCoordinates) :
    (F.kernelPoint (arrowKernel f x)).toMul = (U.kernelPoint x).toMul ≫ f.val := by
  letI := f.property.1
  exact U.kernelLinearMap_spec F f.val f.property.2 x

theorem actionFMCompose (P : ActionFMRep F)
    (u : U.kernelCoordinates →ₗ[K] F.kernelCoordinates)
    (q : arrows U P.extn) (hq : ∀ x, arrowKernel q x = P.basis (u x))
    (g : arrows P.extn F) (hg : ∀ x, arrowKernel g (P.basis x) = x) :
    ∃ f : arrows U F, arrowKernel f = u := by
  letI := q.property.1
  letI := g.property.1
  let f : arrows U F := ⟨q.val ≫ g.val, inferInstance, by
    rw [Category.assoc, g.property.2, q.property.2]⟩
  refine ⟨f, LinearMap.ext fun x => ?_⟩
  have h : (F.kernelPoint (arrowKernel f x)).toMul = (F.kernelPoint (u x)).toMul := by
    rw [actionFMKernel]
    change (U.kernelPoint x).toMul ≫ q.val ≫ g.val = _
    rw [← Category.assoc, ← actionFMKernel q, hq, ← actionFMKernel g, hg]
  have eq := F.faithful (fieldSource K) (Additive.toMul.injective h)
  funext i
  exact (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.injective (congrFun eq i)

theorem actionJinFM (jin : ActionJinModel a b) (fm : ActionJinFM jin) :
    ActionJinClassification jin := by
  intro B e he hi
  obtain ⟨E,hd,push⟩ := fm B e he hi
  refine ⟨E,hd,?_⟩
  intro D
  obtain ⟨P,hP,⟨u,g,_,hg⟩,inj⟩ := push D
  obtain ⟨q,hq,_⟩ := hP u
  refine ⟨u,actionFMCompose (P u) u q hq g hg,?_⟩
  rintro v ⟨f,hf⟩
  obtain ⟨_,_,fac⟩ := hP v
  obtain ⟨t,_,ht⟩ := fac (actionFMTarget D) f (fun x => DFunLike.congr_fun hf x)
  apply inj
  exact (Quot.sound (r := actionFMRel) (a := P v) (b := actionFMTarget D)
    ⟨t,ht⟩).trans (Quot.sound (r := actionFMRel) (a := P u) (b := actionFMTarget D) ⟨g,hg⟩).symm

#print axioms actionFMCompose
#print axioms actionJinFM
end Q484.HeightFull
