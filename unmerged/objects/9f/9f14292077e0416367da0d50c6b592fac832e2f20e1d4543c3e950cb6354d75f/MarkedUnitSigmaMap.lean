import Q484.HeightFull.MarkedUnitSigma

namespace Q484.Height.SigmaExtension
variable {A B K F : Type} [AddCommGroup A] [AddCommGroup B] [Field K] [Field F]
  (E : SigmaExtension A K) (D : SigmaExtension B F) (f : K →+* F) (j : A →+ B)
  (h : ∀ x y z, (D.μ (j x) (j y) (j z)).toMul = Units.map f.toMonoidHom (E.μ x y z).toMul)
  (b : A)

def sigmaPointMap (h : ∀ x y z, (D.μ (j x) (j y) (j z)).toMul =
    Units.map f.toMonoidHom (E.μ x y z).toMul) (b : A) : E.Point b →+ D.Point (j b) :=
  AddMonoidHom.mk' (fun x => ⟨j x.base, Additive.ofMul (Units.map f.toMonoidHom x.value.toMul)⟩) (by
    intro x y
    apply Point.ext
    · exact map_add j _ _
    · change Additive.ofMul (Units.map f.toMonoidHom
        (x.value.toMul * y.value.toMul * (E.μ x.base y.base b).toMul)) =
        Additive.ofMul (Units.map f.toMonoidHom x.value.toMul *
          Units.map f.toMonoidHom y.value.toMul * (D.μ (j x.base) (j y.base) (j b)).toMul)
      apply congrArg Additive.ofMul; rw [map_mul (Units.map f.toMonoidHom),map_mul (Units.map f.toMonoidHom),h])

theorem sigmaPointMap_kernel (z : (E.projection b).ker) (w : (D.projection (j b)).ker)
    (he : E.sigmaPointMap D f j h b z.val = w.val) :
    Units.map f.toMonoidHom (E.kernelValue b z).toMul = (D.kernelValue (j b) w).toMul :=
  congrArg (fun x : D.Point (j b) => x.value.toMul) he

theorem sigmaPointMap_section (x : A) :
    E.sigmaPointMap D f j h b (E.zeroSection b x) = D.zeroSection (j b) (j x) := by
  apply Point.ext
  · rfl
  · exact congrArg Additive.ofMul (map_one (Units.map f.toMonoidHom))

theorem sigmaPointMap_proj (x : E.Point b) :
    j (E.projection b x) = D.projection (j b) (E.sigmaPointMap D f j h b x) := rfl

#print axioms sigmaPointMap
#print axioms sigmaPointMap_kernel
#print axioms sigmaPointMap_section
#print axioms sigmaPointMap_proj
end Q484.Height.SigmaExtension

