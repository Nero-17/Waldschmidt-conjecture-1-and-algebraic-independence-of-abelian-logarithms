import JMapSevenN7GraphDefinitionsOnly
import Q484.AddGraph.Normalized

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Local
open Q484.Projection.ProjectiveChart Q484.AddGraph
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

def n7GraphTriple {I : Type} : I ⊕ (I ⊕ I) → Fin 3 × I
  | .inl k => (0,k)
  | .inr (.inl k) => (1,k)
  | .inr (.inr k) => (2,k)

private theorem n7GraphTriple_surj {I : Type} :
    Function.Surjective (n7GraphTriple (I := I)) := by
  rintro ⟨u,k⟩
  fin_cases u
  · exact ⟨.inl k,rfl⟩
  · exact ⟨.inr (.inl k),rfl⟩
  · exact ⟨.inr (.inr k),rfl⟩

private theorem n7GraphQuotient {K B T H : Type} [Field K] [CommRing B] [Algebra K B]
    [CommRing T] [Algebra K T] (x : H → B) (v : H → T)
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) x))
    (ev : B →ₐ[K] T) (inj : Function.Injective ev) (coord : ∀ t, ev (x t) = v t) :
    let J := RingHom.ker (n7_chart_map (algebraMap K T) v)
    J = RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom ∧
    ∃ E : (MvPolynomial H K ⧸ J) ≃ₐ[K] B,
      ∀ P, E (Ideal.Quotient.mk J P) = MvPolynomial.aeval x P := by
  intro J
  have comp : n7_chart_map (algebraMap K T) v =
      ev.toRingHom.comp (MvPolynomial.aeval (R := K) x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change MvPolynomial.eval₂Hom (algebraMap K T) v (MvPolynomial.C a) =
        ev (MvPolynomial.aeval x (MvPolynomial.C a))
      rw [MvPolynomial.eval₂Hom_C, MvPolynomial.aeval_C, ev.commutes]
    · intro t
      change MvPolynomial.eval₂Hom (algebraMap K T) v (MvPolynomial.X t) =
        ev (MvPolynomial.aeval (R := K) x (MvPolynomial.X t))
      rw [MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X, coord]
  have hk : J = RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom := by
    unfold J
    rw [comp]
    exact RingHom.ker_comp_of_injective _ inj
  refine ⟨hk,?_⟩
  rw [hk]
  exact ⟨Ideal.quotientKerAlgEquivOfSurjective gen,
    Ideal.quotientKerAlgEquivOfSurjective_mk gen⟩

theorem n7GraphCoordinateBridge {K I L : Type} [Field K] [Field L] [Algebra K L]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (i j r : I) (D : Standard A e ![i,j,r])
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) (D.coord (ratios A e ![i,j,r]))))
    (ev : Γ(D.T.left,⊤) →ₐ[K] (n7_graph_pairs A e i j r L → L))
    (inj : Function.Injective ev)
    (coord : ∀ P k,
      ev (D.coord (ratios A e ![i,j,r]) (0,k)) P = n7_graph_variables A e i j r (.inl k) P ∧
      ev (D.coord (ratios A e ![i,j,r]) (1,k)) P = n7_graph_variables A e i j r (.inr (.inl k)) P ∧
      ev (D.coord (ratios A e ![i,j,r]) (2,k)) P = n7_graph_variables A e i j r (.inr (.inr k)) P) :
    let x := D.coord (ratios A e ![i,j,r]) ∘ n7GraphTriple
    let J := RingHom.ker (n7_chart_map (algebraMap K (n7_graph_pairs A e i j r L → L))
      (n7_graph_variables (L := L) A e i j r))
    J = RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom ∧
    ∃ E : (MvPolynomial (I ⊕ (I ⊕ I)) K ⧸ J) ≃ₐ[K] Γ(D.T.left,⊤),
      (∀ P, E (Ideal.Quotient.mk J P) = MvPolynomial.aeval x P) ∧
      ∀ y₀ : I → K, Ideal.map E.toRingEquiv.toRingHom
        (Ideal.span (Set.range (fun k => Ideal.Quotient.mk J
          (MvPolynomial.X (.inr (.inl k)) - MvPolynomial.C (y₀ k))))) =
        Ideal.span (Set.range (fun k => D.coord (ratios A e ![i,j,r]) (1,k) -
          algebraMap K Γ(D.T.left,⊤) (y₀ k))) := by
  intro x J
  have generated : Function.Surjective (MvPolynomial.aeval (R := K) x) := by
    intro b
    obtain ⟨P,hP⟩ := gen b
    obtain ⟨Q,hQ⟩ := MvPolynomial.rename_surjective n7GraphTriple n7GraphTriple_surj P
    refine ⟨Q,?_⟩
    rw [← hQ, MvPolynomial.aeval_rename] at hP
    exact hP
  have compatible : ∀ t, ev (x t) = n7_graph_variables (L := L) A e i j r t := by
    rintro (k | (k | k))
    · exact funext fun P => (coord P k).1
    · exact funext fun P => (coord P k).2.1
    · exact funext fun P => (coord P k).2.2
  obtain ⟨hk,E,hE⟩ := n7GraphQuotient x _ generated ev inj compatible
  refine ⟨hk,E,hE,?_⟩
  intro y₀
  rw [Ideal.map_span, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext k
  change E (Ideal.Quotient.mk J (MvPolynomial.X (.inr (.inl k)) - MvPolynomial.C (y₀ k))) = _
  rw [hE, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
  rfl

#print axioms n7GraphCoordinateBridge
end Q484.PackSeven
