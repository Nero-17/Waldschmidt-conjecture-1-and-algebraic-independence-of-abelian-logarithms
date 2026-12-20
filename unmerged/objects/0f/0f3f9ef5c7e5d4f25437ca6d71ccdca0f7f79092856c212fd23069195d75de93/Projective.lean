import Q484.SignedFull.DirectionFull
namespace Q484.Signed
open Module
open scoped Classical Matrix
variable {L W : Type*} [Field L] [AddCommGroup W] [Module L W]

theorem square_bijective (p a : L) (hp : p ≠ 0) (hd : p + 1 - a ≠ 0)
    (F : Module.End L W) (ω : W) (coord : W ≃ₗ[L] (Fin 2 → L))
    (hω : coord ω = ![1,0]) (hF : coord (F ω) = ![0,1])
    (hrel : F (F ω) = (a/p) • F ω - (1/p) • ω) :
    Function.Bijective (((1-F)^2 : Module.End L W) : W → W) := by
  letI : FiniteDimensional L W := Module.Finite.of_surjective coord.symm.toLinearMap coord.symm.surjective
  have onto : Function.Surjective (((1-F)^2 : Module.End L W) : W → W) := by
    intro x
    exact ⟨correctDeRham coord p a (coord x),
      coord.injective (correctDeRham_spec p a hp hd F ω coord hω hF hrel _)⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr onto,onto⟩

noncomputable def signedCoordinates (e : W ≃ₗ[L] (Fin 2 → L)) (v : W) (i : Bool) : L :=
  if i then -(e v 1) else e v 0

theorem signedCoordinates_smul (e : W ≃ₗ[L] (Fin 2 → L)) (x y : W) (s : L) :
    x = s • y ↔ signedCoordinates e x = s • signedCoordinates e y := by
  constructor
  · rintro rfl
    funext i
    cases i <;> simp [signedCoordinates]
  · intro h
    apply e.injective
    funext i
    fin_cases i
    · simpa [signedCoordinates] using congrFun h false
    · simpa [signedCoordinates] using congrFun h true

variable {E κ ν : Type*} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    [CharZero L] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (Q : E →ₗ[ℚ] L) (T : E →ₗ[ℚ] E →ₗ[ℚ] L) (hs : ∀ x y, T x y = T y x)
    (b : Basis (Fin (finrank ℚ E)) ℚ E) (hi : AlgebraicIndependent ℚ (directionEntries Q T hs b))
    {U V : Submodule ℚ E} (c : Basis κ ℚ U) (d : Basis ν ℚ V)
    (e : W ≃ₗ[L] (Fin 2 → L))

include hs b hi in
theorem actual_regulator_ne (hu : U ≠ ⊥) (x : W)
    (hx : ∃ s : L, s ≠ 0 ∧ signedCoordinates e x = s • basisPR Q T c) : x ≠ 0 := by
  obtain ⟨s,h,hsx⟩ := hx
  rintro rfl
  have hzero : signedCoordinates e 0 = 0 := by funext i; simp [signedCoordinates]
  exact (smul_ne_zero h (basisPR_ne_zero Q T hs b hi c hu)) (hsx.symm.trans hzero)

include hs b hi in
theorem actual_regulator_iff (x y : W)
    (hx : ∃ s : L, s ≠ 0 ∧ signedCoordinates e x = s • basisPR Q T c)
    (hy : ∃ s : L, s ≠ 0 ∧ signedCoordinates e y = s • basisPR Q T d) :
    (∃ t : L, t ≠ 0 ∧ x = t • y) ↔ U = V := by
  obtain ⟨s,hs₀,hx⟩ := hx
  obtain ⟨r,hr,hy⟩ := hy
  rw [← basisPR_projective_iff Q T hs b hi c d]
  constructor
  · rintro ⟨t,ht,h⟩
    have hh := (signedCoordinates_smul e x y t).mp h
    rw [hx,hy,smul_smul] at hh
    refine ⟨s⁻¹ * (t*r),mul_ne_zero (inv_ne_zero hs₀) (mul_ne_zero ht hr),?_⟩
    have hh' := congrArg (fun v : Bool → L => s⁻¹ • v) hh
    simp only [inv_smul_smul₀ hs₀,smul_smul, inv_mul_cancel₀ hs₀, one_smul] at hh'
    exact fun i => congrFun hh' i
  · rintro ⟨t,ht,h⟩
    refine ⟨s*t/r,div_ne_zero (mul_ne_zero hs₀ ht) hr,(signedCoordinates_smul e x y _).mpr ?_⟩
    have h' : basisPR Q T c = t • basisPR Q T d := funext h
    rw [hx,hy,h',smul_smul,smul_smul,div_mul_cancel₀ _ hr]

#print axioms actual_regulator_iff
end Q484.Signed
