import Mathlib.RingTheory.DividedPowerAlgebra.Init
universe u
variable {R U : Type u} [CommRing R] [CommRing U] [Algebra R U]
#synth Algebra R (DividedPowerAlgebra U U)
#synth IsScalarTower R U (DividedPowerAlgebra U U)
example : IsScalarTower R U (DividedPowerAlgebra U U) := by
  apply IsScalarTower.of_algebraMap_eq
  intro r
  rfl
