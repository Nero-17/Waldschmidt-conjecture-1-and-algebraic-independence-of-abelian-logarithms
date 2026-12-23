import JMapSevenN7UniformReductionRadius

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

section
variable {O V I : Type} [CommRing O] [CommRing V]

/-- Contraction of the equations on all the field-valued coordinates. -/
def n7FullChartKernel (baseMap : O →+* L) (T : Set (I → L)) : Ideal (MvPolynomial I O) :=
  ⨅ t : T, RingHom.ker (n7_chart_map baseMap t.val)

theorem n7FullChartMap (baseMap : O →+* V) (v : V →+* L) (hv : Function.Injective v)
    (T : Set (I → L)) (S : Set (I → V)) (sub : ∀ a ∈ S, (fun i => v (a i)) ∈ T) :
    let C := n7FullChartKernel (v.comp baseMap) T
    let D := integralChartIdeal S
    let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp baseMap
    let X := fun i : I => Ideal.Quotient.mk D (MvPolynomial.X i)
    let B := RingHom.ker (n7_chart_map c X)
    C ≤ B ∧ ∃ φ : (MvPolynomial I O ⧸ C) →+* (MvPolynomial I O ⧸ B),
      Function.Surjective φ ∧ φ.comp (Ideal.Quotient.mk C) = Ideal.Quotient.mk B ∧
      ∀ a : I → V, ∀ ha : a ∈ S,
        let F := (chartEval a D (integralChartIdeal_eval ha)).comp (n7_chart_inclusion c X)
        (F.comp φ).comp (Ideal.Quotient.mk C) = n7_chart_map baseMap a := by
  intro C D c X B
  have eval (a : I → V) (ha : a ∈ S) :
      (chartEval a D (integralChartIdeal_eval ha)).comp (n7_chart_map c X) =
        n7_chart_map baseMap a := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp [n7_chart_map,c,chartEval_C]
    · intro i
      simp [n7_chart_map,X,chartEval_X]
  have le : C ≤ B := by
    intro q hq
    change n7_chart_map c X q = 0
    have sep (y : MvPolynomial I V ⧸ D)
        (h : ∀ a : I → V, ∀ ha : a ∈ S, chartEval a D (integralChartIdeal_eval ha) y = 0) :
        y = 0 := by
      apply n7_chart_vanishes S
      intro a
      exact h a.val a.property
    apply sep
    intro a ha
    have e : v.comp (n7_chart_map baseMap a) = n7_chart_map (v.comp baseMap) (fun i => v (a i)) := by
      apply MvPolynomial.ringHom_ext
      · intro b
        simp [n7_chart_map]
      · intro i
        simp [n7_chart_map]
    have zero : n7_chart_map (v.comp baseMap) (fun i => v (a i)) q = 0 := by
      unfold C n7FullChartKernel at hq
      exact Ideal.mem_iInf.mp hq ⟨_,sub a ha⟩
    apply hv
    rw [map_zero]
    rw [← e,RingHom.comp_apply,← eval a ha,RingHom.comp_apply] at zero
    exact zero
  have kill : ∀ q ∈ C, Ideal.Quotient.mk B q = 0 :=
    fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (le h)
  let φ := Ideal.Quotient.lift C (Ideal.Quotient.mk B) kill
  refine ⟨le,φ,?_,Ideal.Quotient.lift_comp_mk C (Ideal.Quotient.mk B) kill,?_⟩
  · intro y
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk C q,rfl⟩
  · intro a ha F
    apply RingHom.ext
    intro q
    exact DFunLike.congr_fun (eval a ha) q

theorem n7FullChartSat {R B : Type} [CommRing R] [CommRing B]
    (φ : R →+* B) (t z : R) :
    JPGeoSatIdeal t (Ideal.span (Set.range (fun _ : Unit => z))) ≤
      Ideal.comap φ (JPGeoSatIdeal (φ t) (Ideal.span (Set.range (fun _ : Unit => φ z)))) := by
  have sub : Ideal.span (Set.range (fun _ : Unit => z)) ≤
      Ideal.comap φ (Ideal.span (Set.range (fun _ : Unit => φ z))) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨_,rfl⟩
    exact Ideal.subset_span (show φ z ∈ Set.range (fun _ : Unit => φ z) from ⟨(),rfl⟩)
  rintro y ⟨n,hn⟩
  change φ y ∈ JPGeoSatIdeal (φ t) (Ideal.span (Set.range (fun _ : Unit => φ z)))
  refine ⟨n,?_⟩
  rw [← map_pow,← map_mul]
  exact sub hn
end

def n7FullFactorRadius {R : Type} [CommRing R] (F : R →+* valuationSubring p L)
    (J : Ideal R) : ℝ :=
  sInf (insert (1 : ℝ) {ε : ℝ | ∃ hε : 0 < ε, ε ≤ 1 ∧
    let D := Q484.Local.reductionIdeal (valuationSubring p L) (fun a => a.property)
      (local_norm p L).2.1 ε hε
    ∃! g : R ⧸ J →+* (↥(valuationSubring p L) ⧸ D),
      g.comp (Ideal.Quotient.mk J) = (Ideal.Quotient.mk D).comp F})

private theorem fullRadiusMono {R B : Type} [CommRing R] [CommRing B]
    [IsNoetherianRing R] [IsNoetherianRing B] (φ : R →+* B)
    (F : B →+* valuationSubring p L) (J : Ideal R) (H : Ideal B)
    (le : J ≤ Ideal.comap φ H) :
    n7FullFactorRadius (F.comp φ) J ≤ n7FullFactorRadius F H := by
  have r := n7ReductionQuotientRadius (F.comp φ) J (IsNoetherian.noetherian J)
  have b := n7ReductionQuotientRadius F H (IsNoetherian.noetherian H)
  unfold n7FullFactorRadius
  rw [r,b,n7_reduction_normalized,n7_reduction_normalized]
  unfold n7_ideal_distance
  apply csSup_le
  · exact ⟨_,0,J.zero_mem,rfl⟩
  · rintro _ ⟨u,hu,rfl⟩
    apply le_csSup _ (show ‖(F (φ u) : L)‖ ∈ (fun x => ‖(F x : L)‖) '' (H : Set B)
      from ⟨φ u,le hu,rfl⟩)
    refine ⟨1,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact (F x).property

theorem n7FullChartContractionRadius {K : Type} [Field K] [Algebra K L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hproj : f ≫ projection I K = A.variety.hom) (i : I) :
    let S := fun j : I => {v : I → valuationSubring p L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) j),
      ∀ k, (v k : L) = affineCoord (Q.toMul.left ≫ f) j h k}
    let T := fun j : I => {v : I → L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) j),
      ∀ k, v k = affineCoord (Q.toMul.left ≫ f) j h k}
    let C := fun j => n7FullChartKernel
      ((valuationSubring p L).subtype.comp (n7_integer_map M)) (T j)
    ∃ N : ℕ, ∀ (P : A.pointsOver L) (x : I → L), Normalized (P.toMul.left ≫ f) x →
      ∀ j : I, ‖x j‖ = 1 →
      ∃ (hj : inChart (P.toMul.left ≫ f) j) (a : I → valuationSubring p L) (ha : a ∈ S j),
      (∀ k, (a k : L) = affineCoord (P.toMul.left ≫ f) j hj k) ∧
      (∀ k, ‖(a k : L)‖ = ‖x k‖) ∧
      let O := n7_integer_ring M
      let D := integralChartIdeal (S j)
      let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp (n7_integer_map M)
      let X := fun t : I => Ideal.Quotient.mk D (MvPolynomial.X t)
      let B := N7ChartRing c X
      let z := Ideal.Quotient.mk (RingHom.ker (n7_chart_map c X)) (MvPolynomial.X i)
      let J := JPGeoSatIdeal (algebraMap O B π) (Ideal.span (Set.range (fun _ : Unit => z)))
      let F := (chartEval a D (integralChartIdeal_eval ha)).comp (n7_chart_inclusion c X)
      let R := MvPolynomial I O ⧸ C j
      let u := Ideal.Quotient.mk (C j) (MvPolynomial.X i)
      let H := JPGeoSatIdeal (algebraMap O R π) (Ideal.span (Set.range (fun _ : Unit => u)))
      C j ≤ RingHom.ker (n7_chart_map c X) ∧
      ∃ φ : R →+* B, Function.Surjective φ ∧
        φ.comp (Ideal.Quotient.mk (C j)) = Ideal.Quotient.mk (RingHom.ker (n7_chart_map c X)) ∧
        φ (algebraMap O R π) = algebraMap O B π ∧ φ u = z ∧ H ≤ Ideal.comap φ J ∧
        let G := F.comp φ
        G.comp (Ideal.Quotient.mk (C j)) = n7_chart_map (n7_integer_map M) a ∧
        let rC := n7FullFactorRadius G H
        let rB := n7FullFactorRadius F J
        ‖x i‖ ≤ rC ∧ rC ≤ rB ∧ ‖(n7_integer_map M π : L)‖ ^ N * rC ≤ ‖x i‖ := by
  classical
  intro S T C
  obtain ⟨N,uniform⟩ := n7UniformReductionRadius M π hirr A f hproj i
  refine ⟨N,?_⟩
  intro P x hx j hm
  obtain ⟨hj,a,ha,coord,norms,lo,up,zero⟩ := uniform P x hx j hm
  refine ⟨hj,a,ha,coord,norms,?_⟩
  intro O D c X B z J F R u H
  have sub : ∀ v ∈ S j, (fun k => (v k : L)) ∈ T j := by
    rintro v ⟨Q,h,e⟩
    exact ⟨Q,h,e⟩
  obtain ⟨le,φ,surj,mk,ev⟩ := n7FullChartMap (n7_integer_map M)
    (valuationSubring p L).subtype (fun _ _ h => Subtype.ext h) (T j) (S j) sub
  have coeff : φ (algebraMap O R π) = algebraMap O B π :=
    DFunLike.congr_fun mk (MvPolynomial.C π)
  have varEq : φ u = z := DFunLike.congr_fun mk (MvPolynomial.X i)
  have sat : H ≤ Ideal.comap φ J := by
    have h := n7FullChartSat φ (algebraMap O R π) u
    rw [coeff,varEq] at h
    exact h
  refine ⟨le,φ,surj,mk,coeff,varEq,sat,?_⟩
  intro G
  refine ⟨ev a ha,?_⟩
  intro rC rB
  letI : IsDiscreteValuationRing (n7_integer_ring M) := n7_integer_dvr M
  letI : IsNoetherianRing B := n7_chart_noetherian c X
  letI : IsNoetherianRing R := by
    change IsNoetherianRing (MvPolynomial I (n7_integer_ring M) ⧸ C j)
    infer_instance
  have comp : rC ≤ rB := fullRadiusMono φ F H J sat
  have hz : G u = a i := by
    change F (φ u) = a i
    rw [varEq]
    exact (n7_chart_point_coefficient_coordinate M π hirr (S j) a ha i).2.1
  obtain ⟨_,bounds⟩ := n7_recovery014_bounds p L (algebraMap O R π) u
  have low : ‖(G u : L)‖ ≤ n7_reduction_sup G H := (bounds G).1
  rw [hz,norms i] at low
  have rad : rC = n7_reduction_sup G H :=
    n7ReductionQuotientRadius G H (IsNoetherian.noetherian H)
  refine ⟨low.trans_eq rad.symm,comp,?_⟩
  exact (mul_le_mul_of_nonneg_left comp (pow_nonneg (norm_nonneg _) N)).trans up

#print axioms n7FullChartKernel
#print axioms n7FullChartMap
#print axioms n7FullChartSat
#print axioms n7FullFactorRadius
#print axioms n7FullChartContractionRadius
end
end Q484.PackSeven
