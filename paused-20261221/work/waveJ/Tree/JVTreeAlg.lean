import Mathlib

namespace Q484.Curve

variable (k R L : Type*) [CommRing k] [CommRing R] [CommRing L]
  [Algebra k R] [Algebra k L]

def specPointAlgEquiv :
    {f : R →+* L // f.comp (algebraMap k R) = algebraMap k L} ≃ (R →ₐ[k] L) where
  toFun f := { f.val with commutes' := fun x => DFunLike.congr_fun f.property x }
  invFun f := ⟨f.toRingHom, RingHom.ext fun x => f.commutes x⟩
  left_inv f := by
    apply Subtype.ext
    apply RingHom.ext
    intro x
    rfl
  right_inv f := by
    apply AlgHom.ext
    intro x
    rfl

variable {k R L} {S M : Type*} [CommRing S] [CommRing M]
  [Algebra k S] [Algebra k M]

def specPointComp (a : S →ₐ[k] R) (b : L →ₐ[k] M)
    (f : {g : R →+* L // g.comp (algebraMap k R) = algebraMap k L}) :
    {g : S →+* M // g.comp (algebraMap k S) = algebraMap k M} :=
  ⟨b.toRingHom.comp (f.val.comp a.toRingHom), by
    apply RingHom.ext
    intro x
    change b (f.val (a (algebraMap k S x))) = algebraMap k M x
    have h : f.val (algebraMap k R x) = algebraMap k L x :=
      DFunLike.congr_fun f.property x
    rw [a.commutes, h, b.commutes]⟩

theorem specPointAlgEquiv_natural (a : S →ₐ[k] R) (b : L →ₐ[k] M)
    (f : {g : R →+* L // g.comp (algebraMap k R) = algebraMap k L}) :
    specPointAlgEquiv k S M (specPointComp a b f) =
      b.comp ((specPointAlgEquiv k R L f).comp a) := by
  apply AlgHom.ext
  intro x
  rfl

theorem specPointAlgEquiv_symm_natural (a : S →ₐ[k] R) (b : L →ₐ[k] M)
    (f : R →ₐ[k] L) :
    (specPointAlgEquiv k S M).symm (b.comp (f.comp a)) =
      specPointComp a b ((specPointAlgEquiv k R L).symm f) := by
  apply Subtype.ext
  apply RingHom.ext
  intro x
  rfl

end Q484.Curve
