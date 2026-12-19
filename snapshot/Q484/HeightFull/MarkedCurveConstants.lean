import Q484.HeightFull.VectorCoefficientsUniform
import Q484.HeightFull.MarkedCurveRatio

namespace Q484.HeightFull
open NumberField Q484.Local MvPolynomial Q484.AddChange Module Q484.Height Q484.Height.MarkedProjection
open scoped Classical
set_option maxHeartbeats 2100000

theorem markedConstantsUniform {K J : Type} [Fintype J] [Field K] [NumberField K] (a : J → K) :
    ∃ (M : ℕ) (C : ℝ), 0 < M ∧ 0 ≤ C ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F],
      let f := fun v : FinitePlace F => Real.log ((v (M:F))⁻¹)
      let g := fun _ : InfinitePlace F => C
      (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ g v) ∧ (∀ s, coefficientCost s f g ≤ Real.log M + C) ∧
        (∀ (v : FinitePlace F) i, v (algebraMap K F (a i)) ≤ Real.exp (f v)) ∧
        (∀ (v : InfinitePlace F) i, v (algebraMap K F (a i)) ≤ Real.exp (g v)) := by
  classical
  let W : Fin 1 → J → MvPolynomial J K := fun _ i => C (a i)
  obtain ⟨_,c,H,hc,hH,h⟩ := fixedW_envelope W
  refine ⟨c,H,hc,hH,?_⟩
  intro F _ _ _
  obtain ⟨_,_,arch,clear⟩ := h F
  refine ⟨integerLog_nonneg _,fun _ => hH,?_,?_,?_⟩
  · intro s
    unfold coefficientCost
    rw [← Finset.sum_mul, infinite_weight_normalized, one_mul]
    exact add_le_add (integerCost_le c hc s) le_rfl
  · intro v i
    have hclear := clear 0 i 0
    simp only [W, coeff_map, coeff_C, if_true] at hclear
    obtain ⟨b,hb⟩ := hclear c (Ideal.subset_span (Set.mem_singleton _))
    rw [map_natCast] at hb
    have vp : 0 < v (c:F) := lt_of_le_of_ne (NonnegHomClass.apply_nonneg v _)
      (Ne.symm ((map_ne_zero v).mpr (Nat.cast_ne_zero.mpr hc.ne')))
    rw [Real.exp_log (inv_pos.mpr vp), ← one_div, le_div_iff₀ vp, mul_comm,
      ← map_mul, hb, ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one F v.maximalIdeal b
  · intro v i
    rw [← InfinitePlace.norm_embedding_eq]
    simpa [W] using arch v.embedding 0 i 0


variable {I L : Type} {K : I → Type} [Field L]
abbrev CurveIndex (K : I → Type) := Bool ⊕ (I × Bool) ⊕ ((Σ i, K i) × Bool)

def curveCoefficient (g₂ g₃ : I → L) (u t : ∀ i, K i → L) : CurveIndex K → L
  | .inl false => 2
  | .inl true => 4
  | .inr (.inl (i,false)) => g₂ i
  | .inr (.inl (i,true)) => g₃ i
  | .inr (.inr (⟨i,j⟩,false)) => u i j
  | .inr (.inr (⟨i,j⟩,true)) => (t i j)⁻¹

def markedAbscissas {F : Type} [Field F] (a : Values (F:=F) K)
    (xp xm : ∀ i, K i → F) (z : F) : Prop :=
  (∃ i, a.W i = z) ∨ ∃ i j, xp i j = z ∨ xm i j = z

theorem curveInputsSplit {F : Type} [Field F] [Algebra L F]
    (a : Values (F:=F) K) (g₂ g₃ : I → L) (u t : ∀ i, K i → L)
    (hu : ∀ i j, a.U i j = algebraMap L F (u i j)) (xp xm : ∀ i, K i → F)
    (z : F) (hz : markedCurveInputs a (algebraMap L F ∘ g₂) (algebraMap L F ∘ g₃)
      (fun i j => algebraMap L F (t i j)) xp xm z) :
    (∃ k, algebraMap L F (curveCoefficient g₂ g₃ u t k) = z) ∨ markedAbscissas a xp xm z := by
  rcases hz with rfl|rfl|⟨i,h|h|h⟩|⟨i,j,h|h|h|h⟩
  · left
    refine ⟨.inl false,?_⟩
    change algebraMap L F (2:L) = (2:F)
    rw [show (2:L) = 1+1 by norm_num, map_add, map_one, one_add_one_eq_two]
  · left
    refine ⟨.inl true,?_⟩
    change algebraMap L F (4:L) = (4:F)
    rw [show (4:L) = (1+1)+(1+1) by norm_num, map_add, map_add, map_one]
    norm_num
  · exact .inl ⟨.inr (.inl (i,false)),h⟩
  · exact .inl ⟨.inr (.inl (i,true)),h⟩
  · exact .inr (.inl ⟨i,h⟩)
  · exact .inl ⟨.inr (.inr (⟨i,j⟩,false)),(hu i j).symm.trans h⟩
  · exact .inl ⟨.inr (.inr (⟨i,j⟩,true)),(map_inv₀ (algebraMap L F) (t i j)).trans h⟩
  · exact .inr (.inr ⟨i,j,.inl h⟩)
  · exact .inr (.inr ⟨i,j,.inr h⟩)

#print axioms markedConstantsUniform
#print axioms curveInputsSplit
end Q484.HeightFull
