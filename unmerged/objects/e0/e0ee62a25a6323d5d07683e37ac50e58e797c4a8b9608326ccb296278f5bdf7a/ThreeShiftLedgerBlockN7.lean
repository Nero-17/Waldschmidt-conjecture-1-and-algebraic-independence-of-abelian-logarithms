import Q484.MixedSlots.ThreeShiftLedgerTranslateN7
import Q484.Crystal.ExceptionNeroRealizationSourceRepresentation
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.Crystal.NeroFirstCopy Q484.MixedSlots Q484.Crystal
attribute [local instance] jetAdditive weierstrassAction
open scoped Classical
set_option backward.isDefEq.respectTransparency true
theorem threeShiftLedgerBlockN7 {I J A : Type} [Fintype I] [Fintype J]
    {k d m n : ℕ} [NeZero (m^n)]
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    {K L M : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [Normal K M] [Normal K L]
    {E : I × Fin 4 → WeierstrassCurve.Affine K} (c : ∀ a, CurveBetti (E a) L)
    (t : Multiplicative (Fin d → ZMod (m^n)) ≃ A)
    (fixed : ∀ g : L ≃ₐ[K] L, g.restrictNormal M = 1 →
      ∀ a, ∀ z : killedBy (m^n) (WeierstrassCurve.Affine.Point ((E a).baseChange L)), g • z.val = z.val) :
    ∃ U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod (m^n)))ˣ,
      (∀ γ : L ≃ₐ[K] L, (U (γ.restrictNormal M)).val =
        physical w first (fun a => (c a).finiteMatrix (m^n) (NeZero.ne (m^n)) γ) e) ∧
      ∀ (γ : L ≃ₐ[K] L) (a : Label I J) (x y : Multiplicative (Fin d → ZMod (m^n))),
    threeShiftSlotProjN7 (m:=m) (k:=n) (threeGridSlotN6 e) a
      (t.symm (threeGridAction t (U (γ.restrictNormal M)) (t (x+y)))) =
    ((c (original w first a)).finiteMatrix (m^n) (NeZero.ne (m^n)) γ).mulVec
      (threeShiftSlotProjN7 (m:=m) (k:=n) (threeGridSlotN6 e) a x +
       threeShiftSlotProjN7 (m:=m) (k:=n) (threeGridSlotN6 e) a y) := by
  obtain ⟨U,hU⟩ := sourceRepresentation w first c (m^n) M fixed e
  exact ⟨U,hU,threeShiftLedgerTranslateN7 w first e c t U hU⟩

#print axioms threeShiftLedgerBlockN7
end Q484.ChartPhysical
