import JMapSevenN7FullOverlapRadius
import JMapSevenN7ReductionSchemeRadius

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
theorem n7IntrinsicFullRadius {K : Type} [Field K] [Algebra K L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hproj : f ≫ projection I K = A.variety.hom) (i : I) :
    let T := fun j : I => {v : I → L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) j),
      ∀ k, v k = affineCoord (Q.toMul.left ≫ f) j h k}
    let C := fun j => n7FullChartKernel
      ((valuationSubring p L).subtype.comp (n7_integer_map M)) (T j)
    let R := fun j => MvPolynomial I (n7_integer_ring M) ⧸ C j
    let Z := fun j k => Ideal.Quotient.mk (C j) (MvPolynomial.X k)
    let H := fun j => JPGeoSatIdeal (algebraMap (n7_integer_ring M) (R j) π)
      (Ideal.span (Set.range (fun _ : Unit => Z j i)))
    let ρ := ‖(n7_integer_map M π : L)‖
    ∃ (N : ℕ) (d : A.pointsOver L → ℝ),
      ∀ (P : A.pointsOver L) (x : I → L), Normalized (P.toMul.left ≫ f) x →
      ∀ (j : I) (hj : inChart (P.toMul.left ≫ f) j) (a : I → valuationSubring p L),
      (∀ k, (a k : L) = affineCoord (P.toMul.left ≫ f) j hj k) →
      ∀ G : R j →+* valuationSubring p L,
      G.comp (Ideal.Quotient.mk (C j)) = n7_chart_map (n7_integer_map M) a →
      let lift := fun (ε : ℝ) (hε : 0 < ε) =>
        let D := Q484.Local.reductionIdeal (valuationSubring p L) (fun b => b.property)
          (local_norm p L).2.1 ε hε
        N7SchemeLift (H j) ((Ideal.Quotient.mk D).comp G)
          ((Ideal.Quotient.mk D).comp (n7_integer_map M))
      G.comp (algebraMap (n7_integer_ring M) (R j)) = n7_integer_map M ∧
      d P = n7FullFactorRadius G (H j) ∧ d P = n7_reduction_sup G (H j) ∧
      0 ≤ d P ∧ ‖x i‖ ≤ d P ∧ ρ ^ N * d P ≤ ‖x i‖ ∧
      (d P = 0 ↔ ¬ inChart (P.toMul.left ≫ f) i) ∧
      ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        (lift ε hε ↔ d P < ε) ∧
        (‖x i‖ < ρ ^ N * ε → lift ε hε) ∧
        (lift ε hε → ‖x i‖ < ε) := by
  classical
  intro T C R Z H ρ
  obtain ⟨N,overlap⟩ := n7FullOverlapRadius M π hirr A f hproj i
  let valid := fun (P : A.pointsOver L) (j : I) (G : R j →+* valuationSubring p L) =>
    ∃ (hj : inChart (P.toMul.left ≫ f) j) (a : I → valuationSubring p L),
      (∀ k, (a k : L) = affineCoord (P.toMul.left ≫ f) j hj k) ∧
      G.comp (Ideal.Quotient.mk (C j)) = n7_chart_map (n7_integer_map M) a
  have unique (P : A.pointsOver L) (j : I) (G F : R j →+* valuationSubring p L)
      (hg : valid P j G) (hf : valid P j F) : G = F := by
    obtain ⟨hj,a,ha,eg⟩ := hg
    obtain ⟨hj',b,hb,ef⟩ := hf
    have ab : a = b := funext fun k => Subtype.ext ((ha k).trans (hb k).symm)
    subst b
    apply RingHom.ext
    intro u
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective u
    exact DFunLike.congr_fun (eg.trans ef.symm) v
  have maximal (P : A.pointsOver L) (x : I → L) (hx : Normalized (P.toMul.left ≫ f) x)
      (j : I) (G : R j →+* valuationSubring p L) (hg : valid P j G) : ‖x j‖ = 1 := by
    obtain ⟨hj,a,ha,_⟩ := hg
    obtain ⟨k,hk⟩ := hx.unit
    refine le_antisymm (hx.bound j) ?_
    calc
      1 = ‖x k‖ := by rw [hk,norm_one]
      _ = ‖x j‖ * ‖(a k : L)‖ := by rw [hx.chart j hj k, norm_mul, ha k]
      _ ≤ ‖x j‖ := mul_le_of_le_one_right (norm_nonneg _) (a k).property
  have existsChart (P : A.pointsOver L) :
      ∃ (j : I) (G : R j →+* valuationSubring p L), valid P j G := by
    obtain ⟨x,hx⟩ := normalized_exists (P.toMul.left ≫ f)
    obtain ⟨j,hj⟩ := hx.unit
    have hm : ‖x j‖ = 1 := by rw [hj,norm_one]
    obtain ⟨G,_,dg,_,_⟩ := overlap P x hx j j hm hm
    obtain ⟨h,a,_,ha,_,_,_,_,_,_,_,_,_,ev,_⟩ := dg
    exact ⟨j,G,h,a,ha,ev⟩
  choose r F hF using existsChart
  let d := fun P => n7FullFactorRadius (F P) (H (r P))
  refine ⟨N,d,?_⟩
  intro P x hx j hj a ha G eg lift
  have hg : valid P j G := ⟨hj,a,ha,eg⟩
  obtain ⟨G₁,F₁,dg,df,eq⟩ := overlap P x hx j (r P)
    (maximal P x hx j G hg) (maximal P x hx (r P) (F P) (hF P))
  obtain ⟨hj₁,b,_,hb,_,_,_,_,_,_,_,_,_,eb,lo,_,hi⟩ := dg
  obtain ⟨hr,c,_,hc,_,_,_,_,_,_,_,_,_,ec,_⟩ := df
  have gEq := unique P j G₁ G ⟨hj₁,b,hb,eb⟩ hg
  have fEq := unique P (r P) F₁ (F P) ⟨hr,c,hc,ec⟩ (hF P)
  have chosen : n7FullFactorRadius F₁ (H (r P)) = d P :=
    congrArg (fun φ : R (r P) →+* valuationSubring p L =>
      n7FullFactorRadius φ (H (r P))) fEq
  have common : n7FullFactorRadius G₁ (H j) = d P := eq.trans chosen
  have same : d P = n7FullFactorRadius G (H j) :=
    common.symm.trans (congrArg (fun φ : R j →+* valuationSubring p L =>
      n7FullFactorRadius φ (H j)) gEq)
  have lower : ‖x i‖ ≤ d P := lo.trans_eq common
  have upper : ρ ^ N * d P ≤ ‖x i‖ := by
    rw [← common]
    exact hi
  have nn := (norm_nonneg _).trans lower
  have pos : 0 < ρ := norm_pos_iff.mpr (n7_integer_small M π hirr).1
  have vanish : d P = 0 ↔ ¬ inChart (P.toMul.left ≫ f) i := by
    rw [← hx.mem i, not_ne_iff]
    constructor
    · intro h
      exact norm_eq_zero.mp (le_antisymm (lower.trans_eq h) (norm_nonneg _))
    · intro h
      rw [h,norm_zero] at upper
      exact le_antisymm (le_of_mul_le_mul_left (by rw [mul_zero]; exact upper)
        (pow_pos pos N)) nn
  have base : G.comp (algebraMap (n7_integer_ring M) (R j)) = n7_integer_map M := by
    apply RingHom.ext
    intro b
    have ev := DFunLike.congr_fun eg (MvPolynomial.C b)
    exact ev.trans (show n7_chart_map (n7_integer_map M) a (MvPolynomial.C b) =
        n7_integer_map M b by simp [n7_chart_map])
  letI : IsDiscreteValuationRing (n7_integer_ring M) := n7_integer_dvr M
  letI : IsNoetherianRing (R j) := by
    change IsNoetherianRing (MvPolynomial I (n7_integer_ring M) ⧸ C j)
    infer_instance
  have fg : (H j).FG := IsNoetherian.noetherian (H j)
  have supEq := same.trans (n7ReductionQuotientRadius G (H j) fg)
  refine ⟨base,same,supEq,nn,lower,upper,vanish,?_⟩
  intro ε hε _
  have crit : lift ε hε ↔ d P < ε := by
    rw [supEq]
    exact (n7ReductionSchemeIff M G base (H j) fg ε hε).2.2.2.2
  refine ⟨crit,?_,fun h => lower.trans_lt (crit.mp h)⟩
  intro small
  exact crit.mpr (lt_of_mul_lt_mul_left (upper.trans_lt small) (pow_nonneg pos.le N))

#print axioms n7IntrinsicFullRadius
end
end Q484.PackSeven
