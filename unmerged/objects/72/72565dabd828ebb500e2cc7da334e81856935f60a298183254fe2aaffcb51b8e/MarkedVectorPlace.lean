import Q484.HeightFull.MarkedVectorLocal
import Q484.HeightFull.MarkedVectorRows
import Q484.HeightFull.VectorPivot
import Q484.HeightFull.VectorBudget
import Q484.HeightFull.VectorCoefficientsUniform
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {K I : Type} [Field K] [NumberField K] [Fintype I] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (i : Fin 3) (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) ≤ V)
    (b₀ : Γ(E.total.left,V)) (R : I → E.points)


include he hV in
theorem markedVectorPlace (A₀ : Fin 5 → K) :
    ∃ (M : I → ℕ) (d C : I → ℝ) (P : ℕ) (G : ℝ),
      (∀ t, 0 < M t) ∧ (∀ t, 0 ≤ d t) ∧ (∀ t, 0 ≤ C t) ∧ 0 < P ∧ 0 ≤ G ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
    ∀ {J : I → Type}
      (a : Values (F := F) J) (Y : I → E.ambientPoints F) (n j : ℕ), 0 < n → j ≤ n →
      (∀ t, n • Y t = j • restrictPoints E.total (fieldPointArrow K F) (R t)) →
      ∀ (hy : ∀ t, (E.project _ (Y t)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i),
      (∀ t, a.B t = ambientEval V (Y t).toMul (hV (hy t)) b₀) →
      let x := fun t => pivotRatios e i (E.project _ (Y t)) (hy t)
      let c := fun i => algebraMap K F (A₀ i)
      ∀ (X Z : I → F),
      (∀ t, Z t^2 + c 0*X t*Z t + c 2*Z t = X t^3 + c 1*X t^2 + c 3*X t + c 4) →
      (∀ t h, x t h = X t ∨ x t h = Z t ∨ x t h = 1) →
      (∀ (v : InfinitePlace F) (r : ℝ), 0 ≤ r → (∀ t, v (X t) ≤ Real.exp r) →
        ∀ t, ‖v.embedding (a.B t)‖ ≤ Real.exp (C t + d t * (3*r + 2*G + 4))) ∧
      ∀ (v : FinitePlace F) (r : ℝ), 0 ≤ r → (∀ t, v (X t) ≤ Real.exp r) →
        let L := fun b : ℕ => Real.log ((v (b:F))⁻¹)
        (∀ t, v (a.B t) ≤ Real.exp (L (M t) + d t * (3*r + 2*L P + (L (M t) + L n)))) ∧
        ∀ {Cp : Type} [NormedField Cp] (q : ℕ) [Fact q.Prime] [NormedAlgebra ℚ_[q] Cp]
          (σ : F →+* Cp) (s : ℝ), 0 ≤ s → (∀ z, v z ^ s = ‖σ z‖) →
          let Lq := fun b : ℕ => Real.log (‖(b:ℚ_[q])‖⁻¹)
          ∀ t, ‖σ (a.B t)‖ ≤ Real.exp (Lq (M t) +
            d t * (3*(r*s) + 2*Lq P + (Lq (M t) + Lq n))) := by
  obtain ⟨M,d,C,hM,hd,hC,loc⟩ := markedVectorLocal E e he i V hV b₀ R
  obtain ⟨P,G,hP,hG,hcf⟩ := Q484.Height.vectorCoefficientsUniform A₀
  refine ⟨M,d,C,P,G,hM,hd,hC,hP,hG,?_⟩
  intro F _ _ _ J a Y n j hn hj hY hy hb x c X Z eqn hx
  obtain ⟨hf,hg,_,hf',hg'⟩ := hcf F
  let l := fun v : FinitePlace F => ∑ t, logSize (x t) v.1
  let u := fun v : InfinitePlace F => ∑ t, logSize (x t) v.1
  constructor
  · intro v r hr hv t
    have ht := loc F a Y n j hn hj hY hy hb l
      (fun w => if w = v then 3*r + 2*G + 4 else u w)
      (fun w t => Finset.single_le_sum (f := fun i => logSize (x i) w.1)
        (fun i _ => logSize_nonneg _ _) (Finset.mem_univ t))
      (by
        intro w i
        split
        · subst w
          exact Q484.Height.vectorPivotLog v.1 (eqn i) hG hr
            (hg' v 0) (hg' v 1) (hg' v 2) (hg' v 3) (hg' v 4) (hv i) (x i) (hx i)
        · exact Finset.single_le_sum (f := fun i => logSize (x i) w.1)
            (fun i _ => logSize_nonneg _ _) (Finset.mem_univ i))
    simpa only [if_true, eq_self] using ht.2 v t
  intro v r hr hv L
  have ht := loc F a Y n j hn hj hY hy hb
    (fun w => if w = v then 3*r + 2*L P else l w) u
    (by
      intro w i
      split
      · subst w
        exact Q484.Height.vectorPivotLogFinite v (eqn i) (hf v) hr
          (hf' v 0) (hf' v 1) (hf' v 2) (hf' v 3) (hf' v 4) (hv i) (x i) (hx i)
      · exact Finset.single_le_sum (f := fun i => logSize (x i) w.1)
          (fun i _ => logSize_nonneg _ _) (Finset.mem_univ i))
    (fun w t => Finset.single_le_sum (f := fun i => logSize (x i) w.1)
      (fun i _ => logSize_nonneg _ _) (Finset.mem_univ t))
  have hf₀ (t : I) : v (a.B t) ≤ Real.exp (L (M t) + d t * (3*r + 2*L P + (L (M t) + L n))) := by
    simpa only [if_true, eq_self] using ht.1 v t
  refine ⟨hf₀,?_⟩
  intro Cp _ q _ _ σ s hs hσ Lq t
  rw [← hσ]
  refine (Real.rpow_le_rpow (NonnegHomClass.apply_nonneg v _) (hf₀ t) hs).trans ?_
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have hlog (b : ℕ) (h : 0 < b) : L b * s = Lq b :=
    Q484.Height.integerLog_receive q b h v σ s hσ
  rw [← hlog _ (hM t), ← hlog _ hP, ← hlog _ hn]
  exact le_of_eq (congrArg Real.exp (by ring))

#print axioms markedVectorPlace
end Q484.HeightFull
