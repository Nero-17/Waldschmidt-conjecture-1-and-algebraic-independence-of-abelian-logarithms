import Q484.Curve.WeilCoordinates
namespace Q484.Curve
open scoped TensorProduct Classical
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ

def tower1638Idem (i : Fin 5) : Ω ⊗[ℚ] DescentField :=
  weilCoordinates.symm (Pi.single i 1)

theorem tower1638Coord (i j : Fin 5) :
    weilCoordinates (tower1638Idem i) j = if j = i then 1 else 0 := by
  simp [tower1638Idem, Pi.single_apply]

theorem tower1638Ortho (i j : Fin 5) :
    tower1638Idem i * tower1638Idem j = if i = j then tower1638Idem i else 0 := by
  apply weilCoordinates.injective
  funext k
  by_cases h : i = j
  · subst j
    by_cases hk : k = i <;> simp [tower1638Coord,hk]
  · by_cases hk : k = i
    · subst k
      simp [tower1638Coord,h]
    · simp [tower1638Coord,h,hk]

theorem tower1638Sum : ∑ i : Fin 5, tower1638Idem i = 1 := by
  apply weilCoordinates.injective
  rw [map_sum,map_one]
  funext j
  simp [Finset.sum_apply,tower1638Coord]

theorem tower1638Galois (σ : Ω ≃ₐ[ℚ] Ω) (i : Fin 5) :
    Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id ℚ DescentField) (tower1638Idem i) =
      tower1638Idem (absoluteFive σ i) := by
  apply weilCoordinates.injective
  funext j
  obtain ⟨k,rfl⟩ := (absoluteFive σ).surjective j
  rw [weilCoordinates_galois, tower1638Coord, tower1638Coord]
  by_cases h : k = i <;> simp [h]

theorem tower1638Split (x : Ω ⊗[ℚ] DescentField) :
    (∑ i : Fin 5, weilCoordinates x i • tower1638Idem i) = x := by
  apply weilCoordinates.injective
  rw [map_sum]
  funext j
  simp [Finset.sum_apply, tower1638Coord, smul_eq_mul]

theorem tower1638Pure (a : Ω) (b : DescentField) :
    (∑ i : Fin 5, (a * algebraicFive i b) • tower1638Idem i) = a ⊗ₜ[ℚ] b := by
  simpa only [weilCoordinates_tmul] using tower1638Split (a ⊗ₜ[ℚ] b)

#print axioms tower1638Galois
#print axioms tower1638Pure
end
end Q484.Curve
