import Q484.MixedSlots.ThreeShiftCoords
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.MixedSlots Q484.Crystal WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {N : ℕ} [NeZero N] {E : Fin 3 → WeierstrassCurve.Affine K}
  (d : ∀ i, CurveBetti (E i) L) (e : Fin 6 ≃ Fin 3 × Fin 2)
  {A : Type} (t : Multiplicative (Fin 6 → ZMod N) ≃ A)
  {M : Type} [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L] [Normal K M]
  (U : (M ≃ₐ[K] M) →* (Matrix (Fin 6) (Fin 6) (ZMod N))ˣ)
  (hU : ∀ g : L ≃ₐ[K] L, (U (g.restrictNormal M)).val =
      (threeShiftColumn (fun i => (d i).finiteMatrix N (NeZero.ne N) g)).submatrix e e)

theorem threeGridLabelOnto (i : Fin 3) :
    Function.Surjective (fun y => threeShiftLabel d e t y i) := by
  intro P
  let v := (d i).basis N (NeZero.ne N) P
  let w : Fin 6 → ZMod N := fun j => if (e j).2 = 0 then v.1 else v.2
  refine ⟨t (Multiplicative.ofAdd w),?_⟩
  dsimp only [threeShiftLabel]
  rw [Equiv.symm_apply_apply]
  apply ((d i).basis N (NeZero.ne N)).injective
  rw [AddEquiv.apply_symm_apply]
  change (w (e.symm (i,0)),w (e.symm (i,1))) = v
  simp [w]

include hU in
theorem threeGridTorsionXY [IsGalois M L] (i : Fin 3) :
    ∃ a : Point ((E i).baseChange L) → Bool → M,
      ∀ P, N • P = 0 → ∀ b, algebraMap M L (a P b) = affineCoords _ P b := by
  classical
  have desc (P : Point ((E i).baseChange L)) (b : Bool) :
      ∃ v : M, N • P = 0 → algebraMap M L v = affineCoords _ P b := by
    by_cases hp : N • P = 0
    · suffices h : affineCoords _ P b ∈ Set.range (algebraMap M L) by
        obtain ⟨v,hv⟩ := h
        exact ⟨v,fun _ => hv⟩
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
      intro g
      have hg : (g.restrictScalars K).restrictNormal M = 1 := by
        apply AlgEquiv.ext
        intro x
        apply (algebraMap M L).injective
        rw [AlgEquiv.restrictNormal_commutes]
        exact g.commutes x
      obtain ⟨y,hy⟩ := threeGridLabelOnto d e (Equiv.refl (Multiplicative (Fin 6 → ZMod N))) i ⟨P,hp⟩
      have hfix := threeShiftLabel_fixed d e (Equiv.refl (Multiplicative (Fin 6 → ZMod N))) U hU
        (g.restrictScalars K) hg y i
      dsimp only at hy
      rw [hy] at hfix
      have act : g (affineCoords _ P b) = affineCoords _ ((g.restrictScalars K) • P) b := by
        cases P with
        | zero => exact map_zero g
        | some x y h => cases b <;> rfl
      exact act.trans (congrArg (fun Q => affineCoords _ Q b) hfix)
    exact ⟨0,fun h => (hp h).elim⟩
  choose a ha using desc
  exact ⟨a,fun P hp b => ha P b hp⟩
#print axioms threeGridLabelOnto
#print axioms threeGridTorsionXY
end
end Q484.ChartPhysical

