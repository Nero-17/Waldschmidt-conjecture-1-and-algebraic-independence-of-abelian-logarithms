import JMapSevenN7GraphDefinitionsOnly
import Q484.AddGraph.Points
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Local
open Q484.Projection.ProjectiveChart Q484.AddGraph
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000

theorem n7_graph_point_faithful {K L B T : Type} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] [CommRing B] [Algebra K B] [Algebra.FiniteType K B] [IsReduced B]
    (ev : B →ₐ[K] (T → L)) (realize : ∀ φ : B →ₐ[K] L, ∃ t : T, ∀ b, ev b t = φ b) :
    Function.Injective ev := by
  haveI : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := K)
  intro b c h
  have hz : b - c ∈ (⊥ : Ideal B).radical := by
    rw [Ideal.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro J ⟨_,hJ⟩
    letI : J.IsMaximal := hJ
    letI : Field (B ⧸ J) := Ideal.Quotient.field J
    haveI := finite_of_finite_type_of_isJacobsonRing K (B ⧸ J)
    let ψ : (B ⧸ J) →ₐ[K] L := IsAlgClosed.lift
    obtain ⟨t,ht⟩ := realize (ψ.comp (Ideal.Quotient.mkₐ K J))
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,sub_eq_zero]
    exact ψ.injective ((ht b).symm.trans ((congrFun h t).trans (ht c)))
  exact sub_eq_zero.mp (IsReduced.eq_zero _ (show IsNilpotent (b-c) from hz))

variable {K I : Type} [Field K] [Fintype I] (A : AbelianVariety K)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e] (i j r : I)
    (L : Type) [Field L] [Algebra K L] (D : Standard A e ![i,j,r])

theorem n7_graph_ev_exists :
    ∃ ev : Γ(D.T.left,⊤) →ₐ[K] (n7_graph_pairs A e i j r L → L),
    ∀ P k, ev (D.coord (ratios A e ![i,j,r]) (0,k)) P =
        n7_graph_variables A e i j r (.inl k) P ∧
      ev (D.coord (ratios A e ![i,j,r]) (1,k)) P =
        n7_graph_variables A e i j r (.inr (.inl k)) P ∧
      ev (D.coord (ratios A e ![i,j,r]) (2,k)) P =
        n7_graph_variables A e i j r (.inr (.inr k)) P := by
  let y := fun P : n7_graph_pairs A e i j r L =>
    ![P.val.1.toMul,P.val.2.toMul,(P.val.1 + P.val.2).toMul]
  have hy (P : n7_graph_pairs A e i j r L) (s : Fin 3) :
      (y P s).left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K (![i,j,r] s) := by
    fin_cases s
    · exact P.property.1
    · exact P.property.2.1
    · exact P.property.2.2
  choose g hg hv using fun P => standard_points A e ![i,j,r] D (y P) (hy P) rfl
  refine ⟨Pi.algHom K _ (fun P => ambientEval ⊤ (g P) trivial),?_⟩
  intro P k
  exact ⟨hv P 0 k,hv P 1 k,hv P 2 k⟩

theorem n7_graph_coord_realize (φ : Γ(D.T.left,⊤) →ₐ[K] L) :
    ∃ P : n7_graph_pairs A e i j r L, ∀ k,
      φ (D.coord (ratios A e ![i,j,r]) (0,k)) =
        n7_graph_variables A e i j r (.inl k) P ∧
      φ (D.coord (ratios A e ![i,j,r]) (1,k)) =
        n7_graph_variables A e i j r (.inr (.inl k)) P ∧
      φ (D.coord (ratios A e ![i,j,r]) (2,k)) =
        n7_graph_variables A e i j r (.inr (.inr k)) P := by
  letI := D.affine
  let H := isAffineOpen_top D.T.left
  let u : Over.mk (chartBase K Γ(D.T.left,⊤)) ⟶ D.T :=
    Over.homMk H.fromSpec (sectionAlgebra_fromSpec (A := D.T) ⊤ H)
  let g : Over.mk (fieldSpecMap K L) ⟶ D.T := chartPull φ ≫ u
  have hφ : ambientEval ⊤ g trivial = φ := by
    have ht : CommRingCat.ofHom (ambientEval ⊤ g trivial).toRingHom =
        CommRingCat.ofHom φ.toRingHom := by
      apply Spec.map_injective
      apply (cancel_mono H.fromSpec).mp
      exact ambientEval_fromSpec ⊤ g trivial H
    exact AlgHom.ext fun b => ConcreteCategory.congr_hom ht b
  let a : Fin 3 → I := ![i,j,r]
  let y := fun s => g ≫ D.p s ≫ chartMap A e a s
  have hy (s : Fin 3) : (y s).left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K (a s) := by
    exact ((affine_U K (a s)).preimage e).range_fromSpec.le
      ⟨(g ≫ D.p s).left (⊥ : PrimeSpectrum L), rfl⟩
  have hadd : y 0 * y 1 = y 2 := by
    have he := congrArg (fun z => g ≫ z) D.eqn
    simp only [MonObj.comp_mul,Category.assoc] at he
    simpa only [y,Model.p,Category.assoc] using he
  have hv (s : Fin 3) (k : I) :
      φ (D.coord (ratios A e a) (s,k)) =
        n7GraphCoord (L := L) ((y s).left ≫ e) (a s) (hy s) k := by
    have hg : g ≫ D.p s = chartPull (pointValues A e a y hy s) := by
      apply Over.OverMorphism.ext
      apply (cancel_mono ((affine_U K (a s)).preimage e).fromSpec).mp
      have he := (pointValues_chart A e a y hy s).symm
      exact congrArg (fun z : Over.mk (fieldSpecMap K L) ⟶ A.variety => z.left) he
    rw [← hφ]
    change ambientEval (A := chartObj A e a s) ⊤ (g ≫ D.p s) trivial
      (chartVars A e a s k) = _
    rw [hg]
    exact (ambientEval_chartPull (pointValues A e a y hy s) (ratios A e a s k)).trans
      (Q484.AddGraph.chartEval e (a s) (y s) (hy s) k)
  have h2 : n7GraphOpen (L := L) ((y 0 * y 1).left ≫ e) r := by
    rw [hadd]
    exact hy 2
  refine ⟨⟨(Additive.ofMul (y 0),Additive.ofMul (y 1)),hy 0,hy 1,h2⟩,fun k =>
    ⟨hv 0 k,hv 1 k,?_⟩⟩
  change φ (D.coord (ratios A e a) (2,k)) =
    n7GraphCoord (L := L) ((y 0 * y 1).left ≫ e) r h2 k
  simp only [hadd]
  exact hv 2 k

#print axioms n7_graph_point_faithful
#print axioms n7_graph_ev_exists
#print axioms n7_graph_coord_realize
end Q484.PackSeven
