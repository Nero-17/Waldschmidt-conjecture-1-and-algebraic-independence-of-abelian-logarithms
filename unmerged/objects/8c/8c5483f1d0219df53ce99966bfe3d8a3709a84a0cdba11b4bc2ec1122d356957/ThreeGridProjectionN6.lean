import Q484.Crystal.ExceptionNeroRealizationSourceAction
import Q484.MixedSlots.ThreeShiftLabels
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.Crystal.NeroFirstCopy
variable {I J : Type} [Fintype I] [Fintype J] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
def threeGridSlotN6 (a : Label I J) : Fin 2 ↪ Fin d where
  toFun i := e (.inr (a,i))
  inj' := by intro i j h; exact congrArg Prod.snd (Sum.inr.inj (e.injective h))

theorem threeGridProjectionN6 {K L M : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [Normal K M] {N : ℕ} [NeZero N]
    {E : I × Fin 4 → WeierstrassCurve.Affine K} (c : ∀ a, CurveBetti (E a) L)
    (U : (M ≃ₐ[K] M) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (hU : ∀ γ : L ≃ₐ[K] L, (U (γ.restrictNormal M)).val =
        physical w first (fun a => (c a).finiteMatrix N (NeZero.ne N) γ) e) :
    ∀ (γ : L ≃ₐ[K] L) (a : Label I J) (x : Fin d → ZMod N) (i : Fin 2),
      (U (γ.restrictNormal M)).val.mulVec x (threeGridSlotN6 e a i) =
        ((c (original w first a)).finiteMatrix N (NeZero.ne N) γ).mulVec
          (fun j => x (threeGridSlotN6 e a j)) i := by
  intro γ a x i
  rw [hU]
  exact sourceAction w first e (fun b => (c b).finiteMatrix N (NeZero.ne N) γ) x a i
#print axioms threeGridProjectionN6
end Q484.ChartPhysical
