import Mathlib

namespace Q484.JointCrystal
open Module
variable {K N : Type} [Field K] [AddCommGroup N] [Module K N]
  (F : Type) [Field F] [Algebra F K] (s s' : Basis (Fin 2) K N) (v : N →ₗ[K] N)
local notation "IdN" => (LinearMap.id : N →ₗ[K] N)

theorem entry75BasisIntertwine (P : (Matrix (Fin 2) (Fin 2) F)ˣ)
    (hp : (algebraMap F K).mapMatrix P.val = LinearMap.toMatrix s' s IdN) :
    (algebraMap F K).mapMatrix P.val * LinearMap.toMatrix s' s' v =
      LinearMap.toMatrix s s v * (algebraMap F K).mapMatrix P.val := by
  rw [hp,← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp]
  rfl

theorem entry75BasisActual
    (alg : ∀ i j, LinearMap.toMatrix s' s IdN i j ∈ Set.range (algebraMap F K)) :
    ∃ P : (Matrix (Fin 2) (Fin 2) F)ˣ,
      (algebraMap F K).mapMatrix P.val = LinearMap.toMatrix s' s IdN ∧
      (algebraMap F K).mapMatrix P.val * LinearMap.toMatrix s' s' v =
        LinearMap.toMatrix s s v * (algebraMap F K).mapMatrix P.val := by
  choose a ha using alg
  let A : Matrix (Fin 2) (Fin 2) F := Matrix.of a
  have hp : (algebraMap F K).mapMatrix A = LinearMap.toMatrix s' s IdN := by
    ext i j
    exact ha i j
  have prod : (algebraMap F K).mapMatrix A * LinearMap.toMatrix s s' IdN = 1 := by
    rw [hp,← LinearMap.toMatrix_comp,LinearMap.id_comp,LinearMap.toMatrix_id]
  have hd := congrArg Matrix.det prod
  rw [Matrix.det_mul,Matrix.det_one] at hd
  have hu : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    intro hz
    have hzero : ((algebraMap F K).mapMatrix A).det = 0 := by
      simpa [Matrix.det_fin_two] using congrArg (algebraMap F K) hz
    rw [hzero,zero_mul] at hd
    exact zero_ne_one hd
  exact ⟨hu.unit,hp,entry75BasisIntertwine F s s' v hu.unit hp⟩

#print axioms entry75BasisIntertwine
#print axioms entry75BasisActual
end Q484.JointCrystal
