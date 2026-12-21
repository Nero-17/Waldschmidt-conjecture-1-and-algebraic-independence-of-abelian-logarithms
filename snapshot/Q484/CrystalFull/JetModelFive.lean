import Q484.CrystalFull.JetModelLine

namespace Q484.CrystalFull
variable {R K S : Type*} [CommRing R] [CommRing S] [NormedField K]

noncomputable def jetModelCoeffs (J : WeierstrassCurve S) : Fin 5 → S :=
  ![J.a₁,J.a₂,J.a₃,J.a₄,J.a₆]

noncomputable def jetModelFive (c d : Fin 5 → R) : WeierstrassCurve (Polynomial R) where
  a₁ := Polynomial.C (c 0) + Polynomial.X * Polynomial.C (d 0)
  a₂ := Polynomial.C (c 1) + Polynomial.X * Polynomial.C (d 1)
  a₃ := Polynomial.C (c 2) + Polynomial.X * Polynomial.C (d 2)
  a₄ := Polynomial.C (c 3) + Polynomial.X * Polynomial.C (d 3)
  a₆ := Polynomial.C (c 4) + Polynomial.X * Polynomial.C (d 4)

theorem jetModelFive_center (c d : Fin 5 → R) :
    (jetModelFive c d).map (Polynomial.evalRingHom 0) =
      (⟨c 0,c 1,c 2,c 3,c 4⟩ : WeierstrassCurve R) := by
  ext1 <;> simp [jetModelFive,WeierstrassCurve.map]

theorem jetModelFive_map (i : R →+* K) (c d : Fin 5 → R) :
    (jetModelFive c d).map (Polynomial.mapRingHom i) = jetModelFive (i ∘ c) (i ∘ d) := by
  ext1 <;> simp [jetModelFive,WeierstrassCurve.map]

end Q484.CrystalFull
