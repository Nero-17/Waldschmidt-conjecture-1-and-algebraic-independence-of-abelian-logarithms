import Q484.Projection.Combine
import Q484.Projection.Homogenize
import Q484.Projection.ProjectiveChartEquiv
open CategoryTheory AlgebraicGeometry
namespace Q484.Projection
open ProjectiveChart MvPolynomial
attribute [local instance] FractionRing.liftAlgebra
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

private theorem n6_fraction_separable (R B : Type) [CommRing R] [IsDomain R] [CharZero R]
    [CommRing B] [IsDomain B] [Algebra R B] [FaithfulSMul R B] [Module.Finite R B] :
    Algebra.IsSeparable (FractionRing R) (FractionRing B) := by
  have : FiniteDimensional (FractionRing R) (FractionRing B) := (fractionTower R B).2.2
  infer_instance

theorem n6TraceUniformSections {F I : Type} [Field F] {X : Scheme.{0}}
    (e : X ⟶ space I F) [IsClosedImmersion e] (i : I)
    {n : ℕ} (w : Fin n → Γ(X, e ⁻¹ᵁ U F i)) :
    ∃ (a : ℕ) (P : Fin n → MvPolynomial I F), ∀ j,
      (P j).IsHomogeneous a ∧
      e.app (U F i) (chartEquiv F i (specialize F i (P j))) = w j := by
  have h (j : Fin n) : ∃ p : poly F i, e.app (U F i) (chartEquiv F i p) = w j := by
    obtain ⟨s, hs⟩ := e.app_surjective (U F i) (affine_U F i) (w j)
    obtain ⟨p, hp⟩ := (chartEquiv F i).surjective s
    exact ⟨p, by rw [hp, hs]⟩
  choose p hp using h
  let a := Finset.univ.sup (fun j => (p j).totalDegree)
  refine ⟨a, fun j => chartHomogenize i (p j) a, fun j => ⟨?_, ?_⟩⟩
  · exact chartHomogenize_homogeneous i (p j)
      (Finset.le_sup (f := fun k => (p k).totalDegree) (Finset.mem_univ j))
  · rw [specialize_chartHomogenize]
    exact hp j

theorem n6ChartTraceBasis {F I T : Type} [Field F] [CharZero F] [Fintype T]
    {X : Scheme.{0}} (e : X ⟶ space I F) [IsClosedImmersion e] (i : I)
    [IsDomain Γ(X, e ⁻¹ᵁ U F i)] {g : ℕ}
    (q : MvPolynomial (Fin g) F →+* Γ(X, e ⁻¹ᵁ U F i))
    (hi : Function.Injective q) (hf : q.Finite)
    (t : Fin g → Γ(X, e ⁻¹ᵁ U F i)) (ht : ∀ j, q (MvPolynomial.X j) = t j)
    (z : T → Γ(X, e ⁻¹ᵁ U F i)) :
    let B := Γ(X, e ⁻¹ᵁ U F i)
    let R := MvPolynomial (Fin g) F
    letI : Algebra R B := q.toAlgebra
    letI : Algebra F B := (q.comp (algebraMap F R)).toAlgebra
    letI : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (FractionRing R) (FractionRing B))
      (w : Fin n → B) (A : Matrix (Fin n) (Fin n) R),
      (∀ j, algebraMap B (FractionRing B) (w j) = b j) ∧ A.det ≠ 0 ∧
      (algebraMap R (FractionRing R)).mapMatrix A = Algebra.traceMatrix (FractionRing R) b ∧
      q A.det ≠ 0 ∧
      (∃ (a : ℕ) (P : Fin n → MvPolynomial I F), ∀ j,
        (P j).IsHomogeneous a ∧ e.app (U F i) (chartEquiv F i (specialize F i (P j))) = w j) ∧
      Function.Surjective (localizedGenerators (Fin g) F w (q A.det)) ∧
      SectionBounds F z t w (q A.det) := by
  let B := Γ(X, e ⁻¹ᵁ U F i)
  let R := MvPolynomial (Fin g) F
  letI : Algebra R B := q.toAlgebra
  letI : Algebra F B := (q.comp (algebraMap F R)).toAlgebra
  letI : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  letI : Module.Finite R B := hf
  letI : IsScalarTower F R B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsIntegrallyClosed R := UniqueFactorizationMonoid.instIsIntegrallyClosed
  obtain ⟨n,b,w,A,hw,hd,hA⟩ := fraction_trace_basis R B
  letI : IsScalarTower R B (FractionRing B) := (fractionTower R B).1
  letI : IsScalarTower R (FractionRing R) (FractionRing B) := (fractionTower R B).2.1
  letI : FiniteDimensional (FractionRing R) (FractionRing B) := (fractionTower R B).2.2
  letI : Algebra.IsSeparable (FractionRing R) (FractionRing B) := n6_fraction_separable R B
  obtain ⟨hs,hbound⟩ := combine_chart (F := F) (B := B) (σ := Fin g) (ι := Fin n)
    (K := FractionRing R) (L := FractionRing B) z b w hw A hA
  refine ⟨n,b,w,A,hw,hd,hA,fun h => hd (hi (h.trans (map_zero q).symm)),
    n6TraceUniformSections e i w,hs,?_⟩
  rw [← show (fun j => q (MvPolynomial.X j)) = t from funext ht]
  exact hbound
end Q484.Projection
