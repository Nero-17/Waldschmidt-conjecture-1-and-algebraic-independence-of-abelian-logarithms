import Q484.MixedSlots.ThreeGridTorsionXY
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.MixedSlots Q484.Crystal WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
theorem threeGridDescentN6 {K L M ι : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L] [Normal K M]
    [IsGalois M L] {N d : ℕ} [NeZero N] {E : ι → WeierstrassCurve.Affine K}
    (betti : ∀ i, CurveBetti (E i) L) (slot : ι → Fin 2 ↪ Fin d)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (hU : ∀ (g : L ≃ₐ[K] L) i, (U (g.restrictNormal M)).val.submatrix (slot i) (slot i) =
      (betti i).finiteMatrix N (NeZero.ne N) g) :
    ∃ a : ∀ i, Point ((E i).baseChange L) → Bool → M,
      ∀ i P, N • P = 0 → ∀ b, algebraMap M L (a i P b) = affineCoords _ P b := by
  classical
  have desc (i : ι) (P : Point ((E i).baseChange L)) (b : Bool) :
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
      have hmat : (betti i).finiteMatrix N (NeZero.ne N) (g.restrictScalars K) = 1 := by
        rw [← hU, hg, map_one, Units.val_one]
        ext x y
        simp [Matrix.one_apply]
      have hfix : (g.restrictScalars K) • P = P := by
        let Q : killedBy N (Point ((E i).baseChange L)) := ⟨P,hp⟩
        suffices h : torsionTranslate N (g.restrictScalars K) Q = Q from congrArg Subtype.val h
        apply ((betti i).basis N (NeZero.ne N)).injective
        let v := (betti i).basis N (NeZero.ne N) Q
        let S : Mat2 (ZMod N) := Matrix.of fun j _ => ![v.1,v.2] j
        have hs := (betti i).finiteAction N (NeZero.ne N) (g.restrictScalars K) S
        rw [hmat,one_mul] at hs
        have hs0 := congrArg (fun X : Mat2 (ZMod N) => X 0 0) hs
        have hs1 := congrArg (fun X : Mat2 (ZMod N) => X 1 0) hs
        simp [pureBlock,pureColumn,S,v] at hs0 hs1
        exact Prod.ext hs0 hs1
      have act : g (affineCoords _ P b) = affineCoords _ ((g.restrictScalars K) • P) b := by
        cases P with
        | zero => exact map_zero g
        | some x y h => cases b <;> rfl
      exact act.trans (congrArg (fun Q => affineCoords _ Q b) hfix)
    exact ⟨0,fun h => (hp h).elim⟩
  choose a ha using desc
  exact ⟨a,fun i P hp b => ha i P b hp⟩
#print axioms threeGridDescentN6
end Q484.ChartPhysical


