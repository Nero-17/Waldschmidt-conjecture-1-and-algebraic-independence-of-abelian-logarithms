import Q484.HeightFull.ChosenBasisChange
import Q484.HeightFull.ChosenGridScale
import Q484.HeightFull.SameCurveAugment

namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
variable {I B : Type} [LinearOrder I] [AddCommGroup B]
    {N : ℕ} [NeZero N] (β β' : killedBy N B ≃+ ZMod N × ZMod N)
    (r : ZMod N ≃+ ZMod N) (n : ℕ) (hn : n.Coprime N)

def rank61SingleMap :
    (SingleCol I (PairIndex I) → ZMod N) →ₗ[ZMod N] (SingleCol I (PairIndex I) → ZMod N) where
  toFun x := ((chosenBasisChange β β' r).trans (chosenGridScale I n hn).symm)
    (x ∘ collapseCol) ∘ selectCol
  map_add' x y := by
    change ((chosenBasisChange β β' r).trans (chosenGridScale I n hn).symm)
      ((x ∘ collapseCol) + (y ∘ collapseCol)) ∘ selectCol = _
    rw [map_add]
    rfl
  map_smul' a x := by
    change ((chosenBasisChange β β' r).trans (chosenGridScale I n hn).symm)
      (a • (x ∘ collapseCol)) ∘ selectCol = _
    rw [map_smul]
    rfl

theorem rank61SingleMap_collapse (x : SingleCol I (PairIndex I) → ZMod N) :
    (rank61SingleMap β β' r n hn x) ∘ collapseCol =
      ((chosenBasisChange β β' r).trans (chosenGridScale I n hn).symm) (x ∘ collapseCol) := by
  funext i
  cases i <;> rfl

variable [Fintype I]
def rank61SingleAct : CoordinateAut (SingleCol I (PairIndex I)) N :=
  LinearEquiv.ofBijective (rank61SingleMap (I:=I) β β' r n hn) (by
    apply Finite.injective_iff_bijective.mp
    intro x y h
    have he : (rank61SingleMap β β' r n hn x) ∘ collapseCol =
        (rank61SingleMap β β' r n hn y) ∘ collapseCol :=
      congrArg (fun z : SingleCol I (PairIndex I) → ZMod N => z ∘ collapseCol) h
    rw [rank61SingleMap_collapse, rank61SingleMap_collapse] at he
    have hxy := ((chosenBasisChange β β' r).trans (chosenGridScale I n hn).symm).injective he
    funext i
    simpa only [Function.comp_apply, collapse_select] using congrFun hxy (selectCol i))

theorem rank61SingleAct_collapse (x : SingleCol I (PairIndex I) → ZMod N) :
    (rank61SingleAct β β' r n hn x) ∘ collapseCol =
      ((chosenBasisChange β β' r).trans (chosenGridScale I n hn).symm) (x ∘ collapseCol) :=
  rank61SingleMap_collapse β β' r n hn x

#print axioms rank61SingleAct_collapse
end
end Q484.HeightGrid
