import Q484.CrystalFull.JetManyFramesForty

namespace Q484.CrystalFull
variable {ι τ F K R : Type*} [CommRing R] [Field F] [NormedField K] [CharZero K]

noncomputable def jetManyOrigin (c : ι → τ) (a₁ a₃ b₂ : τ → F) (x y b : ι → F)
    (j : ι × Fin 3) : F :=
  ![x j.1 + b₂ (c j.1) / 12,
    2 * y j.1 + a₁ (c j.1) * x j.1 + a₃ (c j.1),
    b j.1 + a₁ (c j.1) / 2] j.2

theorem jetManyLongAt_origin (φ : F →+* K) (i : R →+* K) (c : ι → τ)
    (a₁ a₃ b₂ : τ → PowerSeries R) (x y b : ι → PowerSeries R)
    (a₁₀ a₃₀ b₂₀ : τ → F) (x₀ y₀ b₀ : ι → F)
    (ha₁ : ∀ t, i (PowerSeries.constantCoeff (a₁ t)) = φ (a₁₀ t))
    (ha₃ : ∀ t, i (PowerSeries.constantCoeff (a₃ t)) = φ (a₃₀ t))
    (hb₂ : ∀ t, i (PowerSeries.constantCoeff (b₂ t)) = φ (b₂₀ t))
    (hx : ∀ j, i (PowerSeries.constantCoeff (x j)) = φ (x₀ j))
    (hy : ∀ j, i (PowerSeries.constantCoeff (y j)) = φ (y₀ j))
    (hb : ∀ j, i (PowerSeries.constantCoeff (b j)) = φ (b₀ j)) :
    jetManyLongAt c (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b =
      φ ∘ jetManyOrigin c a₁₀ a₃₀ b₂₀ x₀ y₀ b₀ := by
  funext ⟨j,k⟩
  have h12 : φ 12 = 12 := by exact map_ofNat φ 12
  have h2 : φ 2 = 2 := by exact map_ofNat φ 2
  fin_cases k <;> simp [jetManyLongAt,jetLongAt,jetManyOrigin,ha₁,ha₃,hb₂,hx,hy,hb,map_div₀,h12,h2]

#print axioms jetManyLongAt_origin
end Q484.CrystalFull


