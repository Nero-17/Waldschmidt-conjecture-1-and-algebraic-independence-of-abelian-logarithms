import JMapSevenN7ActualFibreExpansion
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Local
open Q484.Projection.ProjectiveChart Q484.AddGraph
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000
set_option maxRecDepth 8192

theorem n7ActualPointExpansion {K I : Type} [Field K] [Fintype I]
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
    y₀ j = 1 ∧
    ∃ P : I → I → I → MvPolynomial (I ⊕ (I ⊕ I)) K,
      (∀ p q, X p * Z q - X q * Z p = ∑ k, MvPolynomial.aeval coords (P p q k) * d k) ∧
      ∀ t : n7_graph_pairs A e i j r L,
        let x := n7GraphCoord (L:=L) (t.val.1.toMul.left ≫ e) i t.property.1
        let y := n7GraphCoord (L:=L) (t.val.2.toMul.left ≫ e) j t.property.2.1
        let u := n7GraphCoord (L:=L) ((t.val.1 + t.val.2).toMul.left ≫ e) r t.property.2.2
        ∃ φ : R →ₐ[K] L,
          (∀ a, φ (coords a) = Sum.elim x (Sum.elim y u) a) ∧
          (∀ k, φ (X k) = x k ∧ φ (Y k) = y k ∧ φ (Z k) = u k) ∧
          (∀ k, φ (d k) = y k - algebraMap K L (y₀ k)) ∧
          ∀ p q, x p * u q - x q * u p =
            ∑ k, MvPolynomial.eval (Sum.elim x (Sum.elim y u))
              (MvPolynomial.map (algebraMap K L) (P p q k)) *
                (y k - algebraMap K L (y₀ k)) := by
  intro B R coords X Y Z z y₀ d
  obtain ⟨diag,_,_,_,_,_,_,P,expand,specialize⟩ :=
    n7ActualFibreExpansion A e he i j r L D hz
  refine ⟨diag,P,expand,?_⟩
  obtain ⟨_,E,evalE,_⟩ := n7GraphActualEquiv A e he i j r L D
  obtain ⟨_,_,ev,legs,_⟩ := n7_graph_full_evaluation A e he i j r L D
  intro t x y u
  let φ : R →ₐ[K] L := ((Pi.evalAlgHom K (fun _ => L) t).comp ev).comp E.toAlgHom
  have all (a : I ⊕ (I ⊕ I)) : φ (coords a) = Sum.elim x (Sum.elim y u) a := by
    change ev (E (Ideal.Quotient.mk B (MvPolynomial.X a))) t = _
    rw [evalE, MvPolynomial.aeval_X]
    rcases a with k | (k | k)
    · exact (legs t k).1
    · exact (legs t k).2.1
    · exact (legs t k).2.2
  have hx (k : I) : φ (X k) = x k := all (.inl k)
  have hy (k : I) : φ (Y k) = y k := all (.inr (.inl k))
  have hu (k : I) : φ (Z k) = u k := all (.inr (.inr k))
  have hd (k : I) : φ (d k) = y k - algebraMap K L (y₀ k) := by
    unfold d
    rw [map_sub,hy,φ.commutes]
  refine ⟨φ,all,fun k => ⟨hx k,hy k,hu k⟩,hd,?_⟩
  intro p q
  have eq : φ (X p * Z q - X q * Z p) =
      ∑ k, MvPolynomial.eval (fun a => φ (coords a))
        (MvPolynomial.map (algebraMap K L) (P p q k)) * φ (d k) :=
    specialize L φ p q
  rw [map_sub,map_mul,map_mul,hx,hx,hu,hu,funext all] at eq
  simpa only [hd] using eq

#print axioms n7ActualPointExpansion
end Q484.PackSeven
