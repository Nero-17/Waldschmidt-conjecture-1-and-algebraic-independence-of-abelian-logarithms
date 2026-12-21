import Q484.Geometry.BasicDenominator

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry

theorem n7ClearSection24 {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U)
    (u : Γ(X,U)) {C F : Type} [CommRing C] [Field F]
    (r : Γ(X,U) →+* C) (j : C →+* F) (s : F)
    (e : Γ(X,X.basicOpen u) →+* C) (onto : Function.Surjective e)
    (comm : ∀ a, e (X.presheaf.map (homOfLE (X.basicOpen_le u)).op a) = r a)
    (hu : j (r u) = s) :
    ∀ x : C, ∃ n : ℕ, ∃ b : Γ(X,U), j x * s ^ n = j (r b) := by
  intro x
  obtain ⟨t,rfl⟩ := onto x
  obtain ⟨n,b,hb⟩ := Q484.Geometry.basicDenominator hU u t
  refine ⟨n,b,?_⟩
  have eq := congrArg e hb
  rw [comm,map_mul,map_pow,comm] at eq
  rw [eq,map_mul,map_pow,hu,mul_comm]

end Q484.HeightFull
