import Q484.MixedSlots.ThreeShiftLedgerBlockN7
import Q484.MixedSlots.ThreeGridManyModelN6
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.MixedSlots Q484.Crystal WeierstrassCurve.Affine
open Q484.FourierCut Q484.Smooth Q484.Arch Q484.Mixed Q484.Local
attribute [local instance] weierstrassAction
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

theorem threeShiftLedgerBettiActionN7
    {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    {N D : ℕ} [NeZero N] {ι : Type} {E : ι → WeierstrassCurve.Affine K}
    (d : ∀ i, CurveBetti (E i) L) (slot : ι → Fin 2 ↪ Fin D)
    {A : Type} (t : Multiplicative (Fin D → ZMod N) ≃ A)
    {M : Type} [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L] [Normal K M]
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin D) (Fin D) (ZMod N))ˣ)
    (act : ∀ (g : L ≃ₐ[K] L) i (x : Fin D → ZMod N) k,
      (U (g.restrictNormal M)).val.mulVec x (slot i k) =
        ((d i).finiteMatrix N (NeZero.ne N) g).mulVec (fun l => x (slot i l)) k)
    (g : L ≃ₐ[K] L) (y : A) (i : ι) :
    g • threeGridBettiSlotPointN7 d t slot y i =
      threeGridBettiSlotPointN7 d t slot (threeGridAction t (U (g.restrictNormal M)) y) i := by
  let T := fun y i => ((d i).basis N (NeZero.ne N)).symm
    ((t.symm y).toAdd (slot i 0),(t.symm y).toAdd (slot i 1))
  let b := threeGridAction t (U (g.restrictNormal M)) y
  have ha : torsionTranslate N g (T y i) = T b i := by
    apply ((d i).basis N (NeZero.ne N)).injective
    have hb : (t.symm b).toAdd = (U (g.restrictNormal M)).val.mulVec (t.symm y).toAdd := by
      simp [b,threeGridAction]
    unfold T
    rw [AddEquiv.apply_symm_apply,hb,act,act]
    let S : Mat2 (ZMod N) := Matrix.of fun k _ => (t.symm y).toAdd (slot i k)
    have hs := (d i).finiteAction N (NeZero.ne N) g S
    apply Prod.ext
    · exact congrArg (fun X : Mat2 (ZMod N) => X 0 0) hs
    · exact congrArg (fun X : Mat2 (ZMod N) => X 1 0) hs
  exact congrArg Subtype.val ha

open Q484.Crystal.NeroFirstCopy
theorem threeShiftLedgerBettiN7 {I J A : Type} [Fintype I] [Fintype J]
    {k d m n : ℕ} [NeZero (m^n)]
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    {K L M : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [Normal K M]
    {E : I × Fin 4 → WeierstrassCurve.Affine K} (c : ∀ a, CurveBetti (E a) L)
    (t : Multiplicative (Fin d → ZMod (m^n)) ≃ A)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod (m^n)))ˣ)
    (hU : ∀ γ : L ≃ₐ[K] L, (U (γ.restrictNormal M)).val =
        physical w first (fun a => (c a).finiteMatrix (m^n) (NeZero.ne (m^n)) γ) e)
    (γ : L ≃ₐ[K] L) (y : A) (a : Label I J) :
    γ • threeGridBettiSlotPointN7 (E := fun i => E (original w first i))
        (fun i => c (original w first i)) t (threeGridSlotN6 e) y a =
      threeGridBettiSlotPointN7 (E := fun i => E (original w first i))
        (fun i => c (original w first i)) t (threeGridSlotN6 e)
        (threeGridAction t (U (γ.restrictNormal M)) y) a :=
  threeShiftLedgerBettiActionN7 (E := fun i => E (original w first i))
    (fun i => c (original w first i)) (threeGridSlotN6 e) t U
    (threeGridProjectionN6 w first e c U hU) γ y a

#print axioms threeShiftLedgerBettiN7
end Q484.ChartPhysical
