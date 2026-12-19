import Mathlib

open CategoryTheory AlgebraicGeometry Opposite Polynomial

namespace Q484.Crystal

universe u

variable {L : Type u} [Field L]

/-- The coefficient map on sections induced by the given structure morphism. -/
noncomputable def exceptionNeroScalars (A : Over (Spec (CommRingCat.of L))) :
    L →+* Γ(A.left, ⊤) :=
  ((ΓSpec.adjunction.homEquiv A.left (op (CommRingCat.of L))).symm A.hom).unop.hom

/-- Two global sections satisfying the Weierstrass polynomial give a map
over the base with those sections as its coordinate pullbacks. -/
theorem exceptionNeroSectionMap (A : Over (Spec (CommRingCat.of L)))
    (V : WeierstrassCurve.Affine L) (x y : Γ(A.left, ⊤))
    (h : V.polynomial.eval₂ (eval₂RingHom (exceptionNeroScalars A) x) y = 0) :
    ∃ f : A ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L V.CoordinateRing))),
      ((Scheme.ΓSpecIso (CommRingCat.of V.CoordinateRing)).inv ≫ f.left.appTop)
        (AdjoinRoot.of V.polynomial X) = x ∧
      ((Scheme.ΓSpecIso (CommRingCat.of V.CoordinateRing)).inv ≫ f.left.appTop)
        (AdjoinRoot.root V.polynomial) = y := by
  let φ : CommRingCat.of V.CoordinateRing ⟶ Γ(A.left, ⊤) :=
    CommRingCat.ofHom (AdjoinRoot.lift (eval₂RingHom (exceptionNeroScalars A) x) y h)
  let ι := CommRingCat.ofHom (algebraMap L V.CoordinateRing)
  have he : ι ≫ φ =
      ((ΓSpec.adjunction.homEquiv A.left (op (CommRingCat.of L))).symm A.hom).unop := by
    ext a
    change AdjoinRoot.lift _ _ h (AdjoinRoot.of V.polynomial (C a)) =
      exceptionNeroScalars A a
    rw [AdjoinRoot.lift_of]
    simp
  let g : A.left ⟶ Spec (CommRingCat.of V.CoordinateRing) :=
    (ΓSpec.adjunction.homEquiv A.left (op (CommRingCat.of V.CoordinateRing))) φ.op
  have hg : g ≫ Spec.map ι = A.hom := by
    calc
      _ = (ΓSpec.adjunction.homEquiv A.left (op (CommRingCat.of L))) (ι ≫ φ).op :=
        (ΓSpec.adjunction.homEquiv_naturality_right φ.op ι.op).symm
      _ = A.hom := by rw [he]; exact Equiv.apply_symm_apply _ _
  refine ⟨Over.homMk g hg, ?_⟩
  have hp : (Scheme.ΓSpecIso (CommRingCat.of V.CoordinateRing)).inv ≫ g.appTop = φ :=
    ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (X := A.left) φ
  change ((Scheme.ΓSpecIso _).inv ≫ g.appTop) _ = x ∧
    ((Scheme.ΓSpecIso _).inv ≫ g.appTop) _ = y
  rw [hp]
  constructor
  · change AdjoinRoot.lift _ _ h (AdjoinRoot.of V.polynomial X) = x
    rw [AdjoinRoot.lift_of]
    simp
  · exact AdjoinRoot.lift_root h

#print axioms exceptionNeroSectionMap

end Q484.Crystal
