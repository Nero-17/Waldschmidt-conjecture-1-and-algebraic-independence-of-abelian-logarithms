import Q484.MixedSlots.ThreeShiftLabels
import Q484.Crystal.AffineChart

namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal Q484.ChartPhysical Q484.Mixed Q484.Crystal WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {N : ℕ} [NeZero N] {E : Fin 3 → WeierstrassCurve.Affine K}
  (d : ∀ i, CurveBetti (E i) L) (e : Fin 6 ≃ Fin 3 × Fin 2)
  {A : Type} (t : Multiplicative (Fin 6 → ZMod N) ≃ A)
  {M : Type} [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L] [Normal K M]
  (U : (M ≃ₐ[K] M) →* (Matrix (Fin 6) (Fin 6) (ZMod N))ˣ)
  (hU : ∀ g : L ≃ₐ[K] L, (U (g.restrictNormal M)).val =
      (threeShiftColumn (fun i => (d i).finiteMatrix N (NeZero.ne N) g)).submatrix e e)

def threeShiftComplexPoint (x : Fin 6 → Fin N) (i : Fin 3) :
    Point (((E i).baseChange L).baseChange ℂ) :=
  (d i).exp ((N : ℚ)⁻¹ • (d i).Λ ((x (e.symm (i,0))).val,(x (e.symm (i,1))).val))

def threeShiftComplexCoords (x : Fin 6 → Fin N) (a : Fin 3 × Bool) : ℂ :=
  affineCoords _ (threeShiftComplexPoint d e x a.1) a.2

include hU in
theorem threeShiftLabel_fixed (g : L ≃ₐ[K] L) (hg : g.restrictNormal M = 1)
    (y : A) (i : Fin 3) : g • (threeShiftLabel d e t y i).val = (threeShiftLabel d e t y i).val := by
  have he (j : Fin 2) := threeShiftLabel_vec e
    (fun k => (d k).finiteMatrix N (NeZero.ne N) g) (t.symm y).toAdd i j
  simp only [← hU g,hg,map_one,Units.val_one,Matrix.one_mulVec] at he
  suffices h : torsionTranslate N g (threeShiftLabel d e t y i) = threeShiftLabel d e t y i from
    congrArg Subtype.val h
  apply ((d i).basis N (NeZero.ne N)).injective
  unfold threeShiftLabel
  rw [AddEquiv.apply_symm_apply]
  let S : Mat2 (ZMod N) := Matrix.of fun k _ => (t.symm y).toAdd (e.symm (i,k))
  have hs := (d i).finiteAction N (NeZero.ne N) g S
  apply Prod.ext
  · exact (congrArg (fun X : Mat2 (ZMod N) => X 0 0) hs).trans (he 0).symm
  · exact (congrArg (fun X : Mat2 (ZMod N) => X 1 0) hs).trans (he 1).symm

variable [Normal K L]
include hU in
theorem threeShiftCoords [IsGalois M L] :
    ∃ values : A → Fin 3 × Bool → M, ∀ (φ : M →+* ℂ) (γ : M ≃ₐ[K] M),
      (∀ z, algebraMap L ℂ (algebraMap M L (γ z)) = φ z) → ∀ y a,
      φ (values y a) = threeShiftComplexCoords d e
        (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) a := by
  have act (g : L ≃ₐ[K] L) (i : Fin 3) (P : Point ((E i).baseChange L)) (b : Bool) :
      g (affineCoords _ P b) = affineCoords _ (g • P) b := by
    cases P with
    | zero => exact map_zero g
    | some x y h => cases b <;> rfl
  have base (i : Fin 3) (P : Point ((E i).baseChange L)) (b : Bool) :
      algebraMap L ℂ (affineCoords _ P b) = affineCoords _ (complexPointEmbedding (E i) L P) b := by
    cases P with
    | zero => exact map_zero _
    | some x y h => cases b <;> rfl
  have desc (y : A) (a : Fin 3 × Bool) : ∃ v : M,
      algebraMap M L v = affineCoords _ (threeShiftLabel d e t y a.1).val a.2 := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    have hg : (g.restrictScalars K).restrictNormal M = 1 := by
      apply AlgEquiv.ext
      intro x
      apply (algebraMap M L).injective
      rw [AlgEquiv.restrictNormal_commutes]
      exact g.commutes x
    exact (act (g.restrictScalars K) a.1 _ a.2).trans
      (congrArg (fun P => affineCoords _ P a.2) (threeShiftLabel_fixed d e t U hU _ hg y a.1))
  choose values hv using desc
  refine ⟨values,?_⟩
  intro φ γ hγ y a
  obtain ⟨g,hg,ha⟩ := threeShiftLabels d e t U hU γ
  have hc := g.restrictNormal_commutes M (values y a)
  rw [hg] at hc
  rw [← hγ,hc,hv,act,base,(ha y a.1).2]
  rfl

include hU in
theorem threeShiftLabel_zero (γ : M ≃ₐ[K] M) (y : A) (i : Fin 3) :
    threeShiftComplexPoint d e (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i = 0 ↔
      (threeShiftLabel d e t y i).val = 0 := by
  obtain ⟨g,_,ha⟩ := threeShiftLabels d e t U hU γ
  unfold threeShiftComplexPoint
  rw [← (ha y i).2, ← map_zero (complexPointEmbedding (E i) L),
    (complexPointEmbedding_injective (E i) L).eq_iff]
  constructor
  · intro h
    have hh := congrArg (fun P : Point ((E i).baseChange L) => g⁻¹ • P) h
    simpa only [inv_smul_smul,smul_zero] using hh
  · intro h
    rw [h,smul_zero]

include hU in
theorem threeShiftChart (γ : M ≃ₐ[K] M) (y : A)
    (keep : ∀ i, (t.symm y).toAdd (e.symm (i,0)) ≠ 0) (i : Fin 3) :
    threeShiftComplexPoint d e (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i ≠ 0 := by
  intro hz
  have h : threeShiftLabel d e t y i = 0 := Subtype.ext
    ((threeShiftLabel_zero d e t U hU γ y i).mp hz)
  have he := congrArg ((d i).basis N (NeZero.ne N)) h
  unfold threeShiftLabel at he
  rw [AddEquiv.apply_symm_apply,map_zero] at he
  exact keep i (congrArg Prod.fst he)

#print axioms threeShiftCoords
#print axioms threeShiftChart
end
end Q484.MixedSlots
