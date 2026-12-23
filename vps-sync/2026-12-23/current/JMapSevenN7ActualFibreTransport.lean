import JMapSevenN7GraphActualEquiv
import JMapSevenN7GraphQuotientUnits

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Local
open Q484.Projection.ProjectiveChart Q484.AddGraph
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

private theorem pullFibreLegs {R S I : Type*} [CommRing R] [CommRing S]
    (f : R ≃+* S) (X Z : I → R) (x z : I → S) (r i : I)
    (hx : ∀ k, f (X k) = x k) (hz : ∀ k, f (Z k) = z k)
    (h : x r * z i = 1) (l : ∀ k, x r * z k = x k) (t : ∀ k, z i * x k = z k) :
    X r * Z i = 1 ∧ IsUnit (X r) ∧ IsUnit (Z i) ∧
    (∀ k, X r * Z k = X k) ∧ (∀ k, Z i * X k = Z k) := by
  have one : X r * Z i = 1 := f.injective (by rw [map_mul,hx,hz,h,map_one])
  have rev : Z i * X r = 1 := (mul_comm _ _).trans one
  let u : Rˣ := ⟨X r,Z i,one,rev⟩
  refine ⟨one,⟨u,rfl⟩,⟨u⁻¹,rfl⟩,?_,?_⟩
  · exact fun k => f.injective (by rw [map_mul,hx,hz,hx,l])
  · exact fun k => f.injective (by rw [map_mul,hz,hx,hz,t])

-- Quotient reduction is independent of the presentation of the section algebra.
private theorem transferActualLegs {K I : Type} [Field K] {S : Type*} [CommRing S]
    [Algebra K S] (v : Fin 3 × I → S) (i r : I) (y₀ : I → K)
    (B : Ideal (MvPolynomial (I ⊕ (I ⊕ I)) K))
    (bridge : ∃ E : (MvPolynomial (I ⊕ (I ⊕ I)) K ⧸ B) ≃ₐ[K] S,
      (∀ P, E (Ideal.Quotient.mk B P) = MvPolynomial.aeval (v ∘ n7GraphTriple) P) ∧
      ∀ y : I → K, Ideal.map E.toRingEquiv.toRingHom
        (Ideal.span (Set.range (fun k => Ideal.Quotient.mk B
          (MvPolynomial.X (.inr (.inl k)) - MvPolynomial.C (y k))))) =
        Ideal.span (Set.range (fun k => v (1,k) - algebraMap K S (y k))))
    (legs :
      let H := Ideal.span (Set.range (fun k => v (1,k) - algebraMap K S (y₀ k)))
      let x := fun k => Ideal.Quotient.mk H (v (0,k))
      let z := fun k => Ideal.Quotient.mk H (v (2,k))
      x r * z i = 1 ∧ IsUnit (x r) ∧ IsUnit (z i) ∧
        (∀ k, x r * z k = x k) ∧ ∀ k, z i * x k = z k) :
    let R := MvPolynomial (I ⊕ (I ⊕ I)) K ⧸ B
    let coords := fun t => Ideal.Quotient.mk B (MvPolynomial.X t)
    let X := fun k => coords (.inl k)
    let Y := fun k => coords (.inr (.inl k))
    let Z := fun k => coords (.inr (.inr k))
    let d := fun k => Y k - algebraMap K R (y₀ k)
    let J := Ideal.span (Set.range d)
    let Q := Ideal.Quotient.mk J
    Q (X r) * Q (Z i) = 1 ∧ IsUnit (Q (X r)) ∧ IsUnit (Q (Z i)) ∧
    (∀ k, Q (X r) * Q (Z k) = Q (X k)) ∧
    (∀ k, Q (Z i) * Q (X k) = Q (Z k)) := by
  intro R coords X Y Z d J Q
  let H := Ideal.span (Set.range (fun k => v (1,k) - algebraMap K S (y₀ k)))
  let q := Ideal.Quotient.mk H
  obtain ⟨E,evalE,spanE⟩ := bridge
  have generators : d = fun k => Ideal.Quotient.mk B
      (MvPolynomial.X (.inr (.inl k)) - MvPolynomial.C (y₀ k)) := by
    funext k
    rw [map_sub]
    rfl
  have image : H = J.map E.toRingEquiv.toRingHom := by
    unfold J
    rw [generators]
    exact (spanE y₀).symm
  let W := Ideal.quotientEquiv J H E.toRingEquiv image
  have coord (t : I ⊕ (I ⊕ I)) : W (Q (coords t)) = q (v (n7GraphTriple t)) := by
    change q (E (Ideal.Quotient.mk B (MvPolynomial.X t))) = _
    exact congrArg q ((evalE (MvPolynomial.X t)).trans (MvPolynomial.aeval_X (v ∘ n7GraphTriple) t))
  exact pullFibreLegs W (fun k => Q (X k)) (fun k => Q (Z k))
    (fun k => q (v (0,k))) (fun k => q (v (2,k))) r i
    (fun k => coord (.inl k)) (fun k => coord (.inr (.inr k)))
    legs.1 legs.2.2.2.1 legs.2.2.2.2

theorem n7ActualFibreTransport {K I : Type} [Field K] [Fintype I]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) (i j r : I)
    (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] (D : Standard A e ![i,j,r])
    (hz : (1 : Over.mk (fieldSpecMap K K) ⟶ A.variety).left
      (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K j) :
    let B := RingHom.ker (n7_chart_map (algebraMap K (n7_graph_pairs A e i j r L → L))
      (n7_graph_variables (L := L) A e i j r))
    let R := MvPolynomial (I ⊕ (I ⊕ I)) K ⧸ B
    let coords := fun t => Ideal.Quotient.mk B (MvPolynomial.X t)
    let X := fun k => coords (.inl k)
    let Y := fun k => coords (.inr (.inl k))
    let Z := fun k => coords (.inr (.inr k))
    let z : Over.mk (fieldSpecMap K K) ⟶ A.variety := 1
    let y₀ := fun k => ambientEval _ z hz (ratios A e ![i,j,r] 1 k)
    let d := fun k => Y k - algebraMap K R (y₀ k)
    let J := Ideal.span (Set.range d)
    let Q := Ideal.Quotient.mk J
    y₀ j = 1 ∧ Q (X r) * Q (Z i) = 1 ∧ IsUnit (Q (X r)) ∧ IsUnit (Q (Z i)) ∧
    (∀ k, Q (X r) * Q (Z k) = Q (X k)) ∧
    (∀ k, Q (Z i) * Q (X k) = Q (Z k)) := by
  intro B R coords X Y Z z y₀ d J Q
  have units := n7GraphQuotientUnits A e he ![i,j,r] D hz
  exact ⟨units.1, transferActualLegs (S := Γ(D.T.left,⊤)) (D.coord (ratios A e ![i,j,r]))
    i r y₀ B (n7GraphActualEquiv A e he i j r L D).2 units.2.2.2⟩

#print axioms n7ActualFibreTransport
end Q484.PackSeven
