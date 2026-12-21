import Q484.MixedFull.TrueVectorJoint
import Q484.PositiveSection.ZeroGridPoint

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.PositiveSection Q484.ReceivingFull
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem trueVectorHeight {K I ρ : Type} [Field K] [NumberField K] [Fintype I] [Fintype ρ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom)
    (i : I) {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (hU : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i) = C.U)
    (R : E.points) (hsil : SilvermanHeight (K := K) A) (dim : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
        {n N : ℕ} [NeZero N] {T : Type} (e : Fin dim ≃ Fin n ⊕ T)
        (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
        (Q : vectorPoints E T F), N • Q.1 = restrictPoints E.total (fieldPointArrow K F) R →
        ∀ y, jointEnvelope (K := F) (fun z => ∃ j, trueVectorTuple e C label Q y j = z)
          (H * (1 + Real.log N) + Real.log N) := by
  obtain ⟨H,hH,h⟩ := grid_height E f hf i C hU R hsil dim
  refine ⟨H,hH,?_⟩
  intro F _ _ _ n N _ T e label Q hQ y
  let L : (Fin dim → ZMod N) →+ fieldRows E.total F :=
    { toFun := fun v => (label (v ∘ e.symm)).1
      map_zero' := by change (label 0).1 = 0; rw [map_zero]; rfl
      map_add' := by
        intro x z
        change (label ((x ∘ e.symm) + (z ∘ e.symm))).1 = _
        rw [map_add]
        rfl }
  let x : FullGrid (Fin dim) N := (y.1,y.2.1 ∘ e,fun j => y.2.2 (e j) ∘ e)
  let Y := fun j : Option (Fin dim) => (gridBlock Q label y (j.map e)).1
  have eq : gridBlock Q.1 L x = Y := by
    funext j
    cases j <;> simp [gridBlock,L,x,Y,Function.comp_def]
  have hN := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N from NeZero.pos N))
  by_cases hy : mixedKeep C Y
  · have keep : chartKeep C Q.1 L x := by
      unfold chartKeep
      rw [eq]
      exact hy
    obtain ⟨a,b,ha,hb,fin,arch,cost⟩ := h F N Q.1 L hQ x keep
    have hc (s) : coefficientCost s a (fun _ => 0) ≤
        H * (1 + Real.log N) - coefficientCost ∅ (fun _ => 0) b := by
      rw [le_sub_iff_add_le]
      simpa [coefficientCost] using cost s
    obtain ⟨g,hg,hs,hle,ht⟩ := letterGoodFiniteRatio N a _ ha hc
    have he : trueVectorTuple e C label Q y =
        mixedTuple C ((y.1.val : F) / N) (gridBlock Q.1 L x) keep := by
      change (if ha : mixedKeep C Y then mixedTuple C ((y.1.val : F) / N) Y ha else 0) = _
      rw [dif_pos hy]
      have aux (Z : Option (Fin dim) → E.ambientPoints F) (hz : Z = Y)
          (hk : mixedKeep C Z) :
          mixedTuple C ((y.1.val : F) / N) Y hy = mixedTuple C ((y.1.val : F) / N) Z hk := by
        subst Z
        rfl
      exact aux _ eq keep
    refine ⟨g,b,hg,hb,?_,?_,?_⟩
    · rintro v _ ⟨j,rfl⟩
      rw [he]
      rcases j with _ | ⟨j,u⟩
      · exact ht v y.1.val
      · exact (fin v j u).trans (Real.exp_le_exp.mpr (hle v))
    · rintro w _ ⟨j,rfl⟩
      rw [he]
      rcases j with _ | ⟨j,u⟩
      · change ‖w.embedding ((y.1.val : F) / N)‖ ≤ _
        rw [map_div₀,map_natCast,map_natCast,norm_div,Complex.norm_natCast,Complex.norm_natCast]
        have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
        exact ((div_le_one hn).mpr (Nat.cast_le.mpr y.1.isLt.le)).trans (Real.one_le_exp (hb w))
      · exact arch w j u
    · intro s
      have hc' := hs s
      simp only [coefficientCost, Finset.sum_empty, mul_zero, Finset.sum_const_zero,
        zero_add, add_zero] at hc' ⊢
      linarith only [hc']
  · have hz : trueVectorTuple e C label Q y = 0 := by
      change (if ha : mixedKeep C Y then mixedTuple C ((y.1.val : F) / N) Y ha else 0) = _
      rw [dif_neg hy]
    refine ⟨fun _ => 0,fun _ => 0,fun _ => le_rfl,fun _ => le_rfl,?_,?_,?_⟩
    · rintro v _ ⟨j,rfl⟩
      simp [hz]
    · rintro v _ ⟨j,rfl⟩
      simp [hz]
    · intro s
      simpa [coefficientCost] using (show 0 ≤ H * (1 + Real.log N) + Real.log N by positivity)

#print axioms trueVectorHeight
end Q484.Mixed
