import Q484.CrystalFull.JetModelFive
import Q484.CrystalFull.JetDiscIntegral

namespace Q484.CrystalFull
open WeierstrassCurve PowerSeries
variable {R F K Ω : Type*} [CommRing R] [Field F] [NormedField K] [Field Ω] [Algebra K Ω]

theorem jetModelGeneric_map (φ : F →+* K) (i : R →+* K)
    (c d : Fin 5 → R) (C D : Fin 5 → F) (eqC : φ ∘ C = i ∘ c) (eqD : φ ∘ D = i ∘ d)
    (ι : PowerSeries K →ₐ[K] Ω) :
    (jetModelFive c d).map ((ι.toRingHom.comp (PowerSeries.map i)).comp
      (Polynomial.aeval (X : PowerSeries R) : Polynomial R →ₐ[R] PowerSeries R).toRingHom) =
    (jetModelFive C D).map
      ((Polynomial.aeval (ι X) : Polynomial K →ₐ[K] Ω).toRingHom.comp (Polynomial.mapRingHom φ)) := by
  have eq : (jetModelFive c d).map (Polynomial.mapRingHom i) =
      (jetModelFive C D).map (Polynomial.mapRingHom φ) := by
    rw [jetModelFive_map,jetModelFive_map,eqC,eqD]
  have ev : (ι.toRingHom.comp (PowerSeries.map i)).comp
      (Polynomial.aeval (X : PowerSeries R) : Polynomial R →ₐ[R] PowerSeries R).toRingHom =
      (Polynomial.aeval (ι X) : Polynomial K →ₐ[K] Ω).toRingHom.comp (Polynomial.mapRingHom i) := by
    apply RingHom.ext
    intro p
    change ι (PowerSeries.map i (Polynomial.aeval (X : PowerSeries R) p)) =
      Polynomial.aeval (ι X) (p.map i)
    rw [← jetSeries_aeval_map,Polynomial.aeval_algHom_apply]
  rw [ev]
  exact congrArg (fun W => WeierstrassCurve.map W
    (Polynomial.aeval (ι X) : Polynomial K →ₐ[K] Ω).toRingHom) eq

theorem jetModelGeneric (φ : F →+* K) (i : R →+* K)
    (c d : Fin 5 → R) (C D : Fin 5 → F) (eqC : φ ∘ C = i ∘ c) (eqD : φ ∘ D = i ∘ d)
    (ι : PowerSeries K →ₐ[K] Ω) :
    let J := jetModelFive c d
    let A := (jetModelFive C D).c₄ * Polynomial.C (12:F)⁻¹
    let B := (jetModelFive C D).c₆ * Polynomial.C (216:F)⁻¹
    let E := (jetModelFive C D).map
      ((Polynomial.aeval (ι X) : Polynomial K →ₐ[K] Ω).toRingHom.comp (Polynomial.mapRingHom φ))
    Polynomial.aeval (ι X) (A.map φ) = E.c₄/12 ∧
    Polynomial.aeval (ι X) (B.map φ) = E.c₆/216 ∧
    ι (PowerSeries.map i (Polynomial.aeval (X : PowerSeries R) J.a₁)) = E.a₁ ∧
    ι (PowerSeries.map i (Polynomial.aeval (X : PowerSeries R) J.a₃)) = E.a₃ ∧
    ι (PowerSeries.map i (Polynomial.aeval (X : PowerSeries R) J.b₂)) = E.b₂ := by
  intro J A B E
  have eq := jetModelGeneric_map φ i c d C D eqC eqD ι
  refine ⟨?_,?_,congrArg WeierstrassCurve.a₁ eq,congrArg WeierstrassCurve.a₃ eq,?_⟩
  · unfold E A
    rw [map_c₄,Polynomial.map_mul,Polynomial.map_C,map_mul,Polynomial.aeval_C,
      map_inv₀,map_ofNat,map_inv₀,map_ofNat,div_eq_mul_inv]
    <;> rfl
  · unfold E B
    rw [map_c₆,Polynomial.map_mul,Polynomial.map_C,map_mul,Polynomial.aeval_C,
      map_inv₀,map_ofNat,map_inv₀,map_ofNat,div_eq_mul_inv]
    <;> rfl
  · have hb := congrArg WeierstrassCurve.b₂ eq
    rw [map_b₂] at hb
    exact hb

end Q484.CrystalFull
