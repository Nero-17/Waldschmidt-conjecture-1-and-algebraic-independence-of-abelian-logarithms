import Q484.CrystalFull.JetModelFivePath
namespace Q484.CrystalFull

theorem descendThreeModelN7 {F K : Type*} [Field F] [Field K]
    (φ : F →+* K) (C D : Fin 5 → F) (u : F) :
    letI : Algebra F K := φ.toAlgebra
    ((jetModelFive C D).map (Polynomial.evalRingHom u)).toAffine.baseChange K =
      (jetModelFive C D).map ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ)) := by
  letI : Algebra F K := φ.toAlgebra
  have he : φ.comp (Polynomial.evalRingHom u) =
      (Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ) := by
    apply RingHom.ext
    intro P
    change φ (P.eval u) = (P.map φ).eval (φ u)
    rw [Polynomial.eval_map_apply]
  change (jetModelFive C D).map (φ.comp (Polynomial.evalRingHom u)) = _
  rw [he]

#print axioms descendThreeModelN7
end Q484.CrystalFull
