import Q484.HeightFull.MarkedUnitSigmaMap
import Q484.HeightFull.MarkedUnitSigmaCompat

namespace Q484.Height.SigmaExtension
variable {A B K F : Type} [AddCommGroup A] [AddCommGroup B] [Field K] [Field F]
  (E : SigmaExtension A K) (D : SigmaExtension B F) (f : K →+* F) (j : A →+ B)
  (h : ∀ x y z, (D.μ (j x) (j y) (j z)).toMul = Units.map f.toMonoidHom (E.μ x y z).toMul)
  (q : A) (x : E.Point q)

theorem sigmaPointMap_apply :
    E.sigmaPointMap D f j h q x =
      ⟨j x.base, Additive.ofMul (Units.map f.toMonoidHom x.value.toMul)⟩ := rfl

@[simp] theorem sigmaPointMap_base :
    (E.sigmaPointMap D f j h q x).base = j x.base := rfl

@[simp] theorem sigmaPointMap_value :
    (E.sigmaPointMap D f j h q x).value =
      Additive.ofMul (Units.map f.toMonoidHom x.value.toMul) := rfl

theorem sigmaPointMap_toMul :
    (E.sigmaPointMap D f j h q x).value.toMul =
      Units.map f.toMonoidHom x.value.toMul := rfl

theorem sigmaPointMap_coe :
    ((E.sigmaPointMap D f j h q x).value.toMul : F) = f (x.value.toMul : K) := rfl

#print axioms sigmaPointMap_apply
#print axioms sigmaPointMap_coe
end Q484.Height.SigmaExtension
