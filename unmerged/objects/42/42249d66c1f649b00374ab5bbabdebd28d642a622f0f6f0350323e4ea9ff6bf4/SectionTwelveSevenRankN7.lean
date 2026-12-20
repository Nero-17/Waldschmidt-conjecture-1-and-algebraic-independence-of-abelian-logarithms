import Q484.Curve.SectionTwelveFiveCp
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj Matrix ComplexConjugate
attribute [local instance] fieldPointModule endTensorModule endTensorTower endRatAlgebra
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 250000

theorem sectionTwelveSevenRankN7 {k F : Type} [Field k] [CharZero k] [Field F] [CharZero F] [IsAlgClosed F] [Algebra F ℂ]
    [Algebra.IsAlgebraic ℚ F] [Algebra k F] [Algebra.IsAlgebraic k F] [Countable F] {d : ℕ}
    (A : AbelianVariety F) (B : AbelianVariety k) (iso : A.variety ≅ ambientBase B.variety F)
    [IsMonHom iso.hom] [IsMonHom iso.inv]
    (main : allPlacesAbelianLogarithm)
    (basis : Basis (Fin d) F (lieSpace A.variety A.origin))
    (p : ℕ) [Fact p.Prime] (embedding : F →+* PadicComplex p)
    (complement : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Z : AbelianVariety F) (j : X.variety ⟶ Z.variety)
        (r : Z.variety ⟶ X.variety) (q : Z.variety ⟶ P.variety),
          IsMonHom r ∧ IsMonHom q ∧ j ≫ r = 𝟙 _ ∧ j ≫ q = i ∧ Etale q.left)
    (E : SigmaExponential A basis)
    (simple : modelSimple A B iso)
    {m : ℕ}
    {D : Type} [DivisionRing D] [CharZero D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    (R : (ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D) (v : Fin m → B.points)
    {n : ℕ} {σ : Type*} [Fintype σ]
    (W : (F ⊗[ℚ] D) ≃ₐ[F] (σ → Matrix (Fin n) (Fin n) F)) :
    letI := embedding.toAlgebra
    let log := A.basisLog basis p (PadicComplex p)
    letI := fieldEndBasisModule B F R
    let Γ := (modelInclusion A B iso).range
    let w := fun j => modelInclusion A B iso (v j)
    let U := Submodule.span ℚ (rationalTensor A.points '' logPreimage Γ log (PadicComplex p))
    ∀ (P : Basis (Fin m) D (ℚ ⊗[ℤ] B.points)), (∀ i, rationalTensor B.points (v i) = P i) →
    d = 4 → m = 2 → n = 1 → Fintype.card σ = 1 → finrank ℤ B.points = 2 →
    divisionSet Γ ⊂ logPreimage Γ log (PadicComplex p) → finrank ℚ U = 4 := by
  classical
  intro log Γ w U P hv hd hm hn hs hr strict
  obtain ⟨a,T,ρ,_,_,_,_,_,_,_,branch⟩ :=
    sectionTwelveFiveCp A B iso main basis p embedding complement E simple R v W P hv
  have small : (∑ s, n * min (a s) (m*n)) < d := by
    calc
      _ ≤ ∑ _s : σ, n * (m*n) := Finset.sum_le_sum fun s _ =>
        Nat.mul_le_mul_left n (min_le_right _ _)
      _ < d := by simp [Finset.sum_const, hs, hd, hm, hn]
  obtain ⟨⟨inc,_,_,_,_,cases⟩,_⟩ := branch small
  rcases cases with ⟨_,_,eq⟩ | ⟨_,rank,_⟩
  · exact (strict.2 eq.subset).elim
  · exact rank.trans (by rw [hr])
#print axioms sectionTwelveSevenRankN7
end Q484.Curve


