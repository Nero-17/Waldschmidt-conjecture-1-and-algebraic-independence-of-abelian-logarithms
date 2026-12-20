import Q484.HeightFull.VectorOriginImage

namespace Q484.HeightFull

theorem vectorOriginEquation {K R V W F : Type} [Field K] [CommRing R] [CommRing V]
    [CommRing W] [Field F] [Algebra K F] [Algebra K R] [Algebra K V]
    [Algebra R V] [IsScalarTower K R V] [Algebra V W]
    (s w h : R) [IsLocalization.Away h V]
    (a b : K) (eqh : h = 1 - algebraMap K R a * s * w - algebraMap K R b * w^2)
    (eqw : w*h = s^3) (gen : Algebra.adjoin K ({s,w} : Set R) = ⊤)
    [IsLocalization.Away (algebraMap R V s) W]
    (j : W →+* F) (const : ∀ k : K, j (algebraMap V W (algebraMap K V k)) = algebraMap K F k) :
    let φ := (j.comp (algebraMap V W)).comp (algebraMap R V)
    φ h = 1 - algebraMap K F a * φ s * φ w - algebraMap K F b * φ w^2 ∧
    φ w * φ h = φ s^3 ∧ φ h ≠ 0 ∧ φ s ≠ 0 ∧
    ∀ z, z ∈ Algebra.adjoin K ({φ s,φ w,(φ h)⁻¹} : Set F) ↔
      ∃ f : V, j (algebraMap V W f) = z := by
  intro φ
  let e : V →ₐ[K] F := { j.comp (algebraMap V W) with commutes' := const }
  have c (k : K) : φ (algebraMap K R k) = algebraMap K F k := by
    change e (algebraMap R V (algebraMap K R k)) = _
    rw [← IsScalarTower.algebraMap_apply,e.commutes]
  have uh : IsUnit (algebraMap R V h) :=
    IsLocalization.map_units V (⟨h,1,pow_one h⟩ : Submonoid.powers h)
  have us : IsUnit (algebraMap V W (algebraMap R V s)) :=
    IsLocalization.map_units W (⟨_,1,pow_one _⟩ : Submonoid.powers (algebraMap R V s))
  refine ⟨?_,?_,(uh.map e).ne_zero,(us.map j).ne_zero,vectorOriginImage s w h gen e⟩
  · rw [eqh,map_sub,map_sub,map_one,map_mul,map_mul,map_mul,map_pow,c,c]
  · rw [← map_mul,eqw,map_pow]

#print axioms vectorOriginEquation
end Q484.HeightFull
