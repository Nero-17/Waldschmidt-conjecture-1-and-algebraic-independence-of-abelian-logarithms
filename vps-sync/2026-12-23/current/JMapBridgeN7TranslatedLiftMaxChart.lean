import JMapSevenN7ExponentialChartStability
import Q484.AddSection.FiniteTorsion
import Q484.AddChange.Presentation

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Local
open Q484.Projection.ProjectiveChart Q484.AddSection Q484.AddBounds Q484.AddGraph
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
attribute [local instance] AbelianVariety.ambientTopology VectorExtension.ambientTopology
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private theorem n7LiftPolyBound {K J : Type} [Field K] (L : Type) [NormedField L]
    [Algebra K L] (P : MvPolynomial J K) :
    ∃ C : ℝ, ∀ x : J → L, (∀ j, ‖x j‖ ≤ 1) → ‖MvPolynomial.aeval x P‖ ≤ C := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    refine ⟨‖algebraMap K L z‖,fun x _ => ?_⟩
    apply le_of_eq
    rw [MvPolynomial.aeval_C]
  | add P Q hp hq =>
    obtain ⟨C,hC⟩ := hp
    obtain ⟨D,hD⟩ := hq
    refine ⟨C+D,fun x hx => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hC x hx) (hD x hx))
  | mul_X P i hp =>
    obtain ⟨C,hC⟩ := hp
    refine ⟨C,fun x hx => ?_⟩
    rw [map_mul,MvPolynomial.aeval_X,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hx i)).trans (hC x hx)

variable {I K L : Type} [Field K] [Fintype I] {A : AbelianVariety K}
    [NontriviallyNormedField L] [Algebra K L]

/- Conditional bridge for N7Error, TeX 884–918. At the translated point
before AddChange.presentation, use n7TranslatedLiftMaxChart with the actual
local tower, cor, dense, E, f, hf, exp, he, h0, o, ho and the very sections
s, hs, hs0 used for presentation. Discharge r0, B and small from the local
lift estimate near zero; projective stability alone does not supply it.
Use the last pair of bounds with the same w and R in presentation and
recheck the N7Error declaration after replacing these parameters. -/
theorem n7TranslatedLiftMaxChart (E : VectorExtension A)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CharZero L]
    [CompleteSpace L] [IsAlgClosed L] {d : ℕ}
    (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M] [Algebra K M] [IsScalarTower K M L]
    (hf : f ≫ projection I K = A.variety.hom) (i : I)
    (exp : (Fin d → L) → E.ambientPoints L) (he : ContinuousAt exp 0) (h0 : exp 0 = 0)
    (o : I → L) (ho : Normalized ((0 : A.pointsOver L).toMul.left ≫ f) o)
    (s : ∀ j, standardObject A f j ⟶ E.total)
    (hs : ∀ j, s j ≫ E.projection = standardMap A f j)
    (hs0 : ∀ j (u : fieldSource K ⟶ standardObject A f j),
      u ≫ standardMap A f j = 1 → u ≫ s j = 1)
    (r0 B : ℝ) (hr0 : 0 < r0) (hB : 0 < B)
    (small : ∀ v : Fin d → L, ‖v‖ ≤ r0 →
      ∃ b : MaxChart f (projectAmbient E L (exp v)), ‖chartVector E f s (exp v) b‖ ≤ B) :
    ∃ C c r R : ℝ, 0 ≤ C ∧ standardErrorBound E f s L C ∧ 0 < c ∧ 0 < r ∧ r ≤ r0 ∧
      1 ≤ R ∧ ∀ (n : ℕ), 0 < n → ¬ p ∣ n → ∀ T : E.ambientPoints L, n • T = 0 →
      ∀ v : Fin d → L, ‖v‖ ≤ r →
      let X := (projectAmbient E L T).toMul.left ≫ f
      let Z := (projectAmbient E L (T + exp v)).toMul.left ≫ f
      (∀ x z : I → L, Normalized X x → Normalized Z z →
        {l | ‖x l‖ = 1} = {l | ‖z l‖ = 1}) ∧
      (∀ w : MaxChart f (projectAmbient E L (T + exp v)),
        ‖chartVector E f s (T + exp v) w‖ ≤ max C B) ∧
      (inChart X i → inChart Z i ∧ (∀ z, Normalized Z z → c ≤ ‖z i‖) ∧
        ∀ w : MaxChart f (projectAmbient E L (T + exp v)),
          1 ≤ R * ‖w.coord i‖ ∧ ‖chartVector E f s (T + exp v) w‖ ≤ R) := by
  classical
  letI : IsUltrametricDist L := (local_norm p L).1
  obtain ⟨P,hP⟩ := standard_error_polynomials E f hf s hs
  choose D hD using fun j => n7LiftPolyBound L (P j)
  obtain ⟨U,hU⟩ := (Set.finite_range D).bddAbove
  let C := max 0 U
  have hc : 0 ≤ C := le_max_left _ _
  have err : standardErrorBound E f s L C :=
    hP L C (fun j x hx => (hD j x hx).trans (le_max_of_le_right (hU (Set.mem_range_self j))))
  obtain ⟨j,_,_,_,_,_,_,_,c,r,_,_,hpos,hr,_,_,_,_,_,_,_,disk⟩ :=
    n7ExponentialChartStability E f p cor dense M hf i exp he h0 o ho
  let R := max 1 (max c⁻¹ (max C B))
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨C,c,min r r0,R,hc,err,hpos,lt_min hr hr0,min_le_right _ _,hR,?_⟩
  intro n hn hpn T ht v hv X Z
  obtain ⟨_,_,_,_,stable⟩ := disk v (le_min_iff.mp hv).1
  obtain ⟨_,idx,sep⟩ := stable T
  obtain ⟨b,hb⟩ := small v (le_min_iff.mp hv).2
  let a := chosenChart f (projectAmbient E L T)
  have ha := chart_padic_torsion E f s hs0 p hc err T a n ht hpn
  have add (w : MaxChart f (projectAmbient E L (T + exp v))) :
      ‖chartVector E f s (T + exp v) w‖ ≤ max C B := by
    apply (pi_norm_le_iff_of_nonneg (hc.trans (le_max_left _ _))).mpr
    intro k
    let y := chartVector E f s (T + exp v) w k
    let z := chartVector E f s T a k + chartVector E f s (exp v) b k
    have hy : ‖y - z‖ ≤ C := chartVector_add E f s err T (exp v) a b w k
    have hz : ‖z‖ ≤ max C B :=
      (IsUltrametricDist.norm_add_le_max (chartVector E f s T a k) (chartVector E f s (exp v) b k)).trans
        (max_le_max ((pi_norm_le_iff_of_nonneg hc).mp ha k)
          ((pi_norm_le_iff_of_nonneg hB.le).mp hb k))
    have H := IsUltrametricDist.norm_add_le_max (y-z) z
    rw [sub_add_cancel] at H
    exact H.trans (max_le (hy.trans (le_max_left _ _)) hz)
  refine ⟨fun x z hx hz => (idx x z hx hz).2.1,add,?_⟩
  intro hi
  obtain ⟨hZ,lower⟩ := sep n hn ht hi
  refine ⟨hZ,lower,fun w => ⟨?_,(add w).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  exact (inv_mul_cancel₀ hpos.ne').symm.le.trans
    (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      (lower w.coord w.normed) hpos.le (zero_le_one.trans hR))

#print axioms n7TranslatedLiftMaxChart
end Q484.PackSeven
