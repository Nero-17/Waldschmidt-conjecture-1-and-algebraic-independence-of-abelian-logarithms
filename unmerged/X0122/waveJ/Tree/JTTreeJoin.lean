import JTTreeKernel
import JTreeDivision

namespace Q484.Curve
open Q484.Geometry
open scoped CategoryTheory.MonObj

theorem abel_curve_from_lattice
    {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed F]
    {A : AbelianVariety k} (milne : A.MilneFiniteFlat)
    {E : Type} [AddCommGroup E] (b : A.pointsOver F ≃+ E)
    {X Y V K : Type*} [AddCommGroup Y] [AddCommGroup V]
    [Field K] [Module K V] [CharZero K]
    (Γ : AddSubgroup E) (f : X → E)
    (q : E →+ Y) (onto : Function.Surjective q) (L : E →+ V)
    (kernel : ∀ a, q a = 0 → a ∈ logPreimage Γ L K)
    (o : X) {g : ℕ}
    (abel : Function.Surjective (fun D : Fin g → X => ∑ i, (f (D i) - f o)))
    (curve : (∀ x, q (f x) = q (f o)) ∨ Function.Surjective (q ∘ f))
    {R C W Z Index : Type*} [CommRing R] [Algebra F R] [Module.Finite F R]
    [Field C] [Algebra F C] [AddCommGroup W] [Module ℚ W] [AddCommGroup Z]
    (expMap : W →+ Z) (basis : Module.Basis Index ℤ expMap.ker) (i : Index)
    (points : {y : Y // (2 : ℕ) • y = 0} ≃ (R →ₐ[F] F))
    (complexPoints : {z : Z // (2 : ℕ) • z = 0} ≃ (R →ₐ[F] C)) :
    Function.Surjective (q ∘ f) ∧ (commonZeros Γ f L K).Infinite :=
  abel_curve_geometric_division milne b Γ f q onto L kernel o abel curve
    (by decide : 0 < (2 : ℕ))
    (lattice_geometric_branch expMap basis i points complexPoints)

end Q484.Curve
