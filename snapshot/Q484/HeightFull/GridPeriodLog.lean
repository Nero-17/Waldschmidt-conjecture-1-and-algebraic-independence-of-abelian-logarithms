import Q484.HeightComplex.FactorModeGrid
import Q484.HeightComplex.FactorModeTwist
import Q484.HeightFull.TwistValue
import Q484.Height.ColumnProduct
import Q484.MixedFull.SignedSample

namespace Q484.Height.ComplexFactor
open Q484.Crystal MarkedProjection Q484.Mixed Q484.FourierCut
open scoped Matrix
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {I : Type} [LinearOrder I] {d N : ℕ} [NeZero N]
    (f : Col I (PairIndex I) ≃ Fin d)

def gridPeriodLift (y : Fin d → ZMod N) : I ⊕ (Bool × Fin 2) → ℤ × ℤ
  | .inl i => (-((y (f (.log i 0))).val : ℤ),-((y (f (.log i 1))).val : ℤ))
  | .inr (false,j) => ((y (f (.fixed 0 j))).val,(y (f (.fixed 1 j))).val)
  | .inr (true,j) => ((y (f (.moving 0 j))).val,(y (f (.moving 1 j))).val)

def gridPeriodCount (I : Type) (m : ℕ) : I ⊕ (Bool × Fin 2) → ℕ
  | .inl _ => m
  | .inr _ => 0

theorem gridPeriodLift_mod (y : Fin d → ZMod N) :
    let x := columnSplit I N (y ∘ f)
    (∀ i : I ⊕ (Bool × Fin 2),
      (((gridPeriodLift f y i).1 : ZMod N), ((gridPeriodLift f y i).2 : ZMod N)) =
        Sum.elim x.1.2.1 (fun a : Bool × Fin 2 =>
          let M := if a.1 then x.2.2 else x.2.1
          (M 0 a.2,M 1 a.2)) i) := by
  intro x i
  rcases i with i | ⟨b,j⟩
  · simp [x,gridPeriodLift,columnSplit]
  · cases b <;> simp [x,gridPeriodLift,columnSplit,splitPureCopies]

private theorem gridPeriodPair (Λ : ℤ × ℤ →+ ℂ) (a : ℤ × ℤ) :
    Λ a = (a.1 : ℂ) * Λ (1,0) + (a.2 : ℂ) * Λ (0,1) := by
  have eq : a = a.1 • ((1,0) : ℤ × ℤ) + a.2 • ((0,1) : ℤ × ℤ) := by
    ext <;> simp [zsmul_eq_mul]
  exact (congrArg Λ eq).trans (by rw [map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul])

theorem gridPeriodLog (Λ quasi : ℤ × ℤ →+ ℂ) (z t : I → ℂ) (γ : PairIndex I → ℂ)
    (y : Fin d → ZMod N) :
    let x := columnSplit I N (y ∘ f)
    let e := (modeColumns I).trans f
    let A := periodForms e (fullPeriods f (twistPeriods Λ quasi) (twistLiftColumns z t) γ)
      (columnFlip ∘ f.symm)
    let p := fun j => (gridPoint (residuePoint y) j : ℂ)
    let k := gridPeriodCount I x.1.1.val
    A.x p = (x.1.1.val : ℂ)/N ∧
    ∀ z' t' : Bool × Fin 2 → ℂ,
      (∀ i, (N:ℂ)*A.z i p = k i * Sum.elim z z' i + Λ (gridPeriodLift f y i)) ∧
      (∀ i, (N:ℂ)*A.t i p = k i * Sum.elim t t' i + quasi (gridPeriodLift f y i)) := by
  intro x e A p k
  let w := flipLabel (columnFlip ∘ f.symm) p
  let Ω := twistPeriods Λ quasi
  let b := pureExtend (twistLiftColumns z t)
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hp (j : Fin d) : p j = ((y j).val : ℂ) / N := by
    change (((((y j).val : ℝ) / (N : ℝ)) : ℝ) : ℂ) = _
    rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
  have hs : w (e none) = (x.1.1.val : ℂ)/N := by
    simp [w,e,x,flipLabel,columnFlip,modeColumns,hp,columnSplit]
  have hl (i : I ⊕ (Bool × Fin 2)) :
      w (logIndex e i 0) = ((gridPeriodLift f y i).1 : ℂ)/N ∧
      w (logIndex e i 1) = ((gridPeriodLift f y i).2 : ℂ)/N := by
    rcases i with i | ⟨c,j⟩
    · simp [w,e,logIndex,flipLabel,columnFlip,modeColumns,hp,gridPeriodLift,neg_div]
    · cases c <;> simp [w,e,logIndex,flipLabel,columnFlip,modeColumns,hp,gridPeriodLift]
  constructor
  · change (analyticMatrix e Ω b (centerExtend γ) *ᵥ w) (e none) = _
    rw [analytic_apply]
    exact hs
  intro z' t'
  constructor
  · intro i
    change (N:ℂ) * (analyticMatrix e Ω b (centerExtend γ) *ᵥ w) (logIndex e i 0) = _
    rw [analytic_log,hs,gridPeriodPair Λ]
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,(hl i).1,(hl i).2]
    have h : b i 0 * (x.1.1.val : ℂ) = k i * Sum.elim z z' i := by
      cases i <;> simp [k,gridPeriodCount,b,pureExtend,twistLiftColumns,mul_comm]
    change (N:ℂ) * (b i 0 * _ + (Λ (1,0) * _ + Λ (0,1) * _)) = _
    rw [← h]
    field_simp
    <;> ring
  · intro i
    change (N:ℂ) * (analyticMatrix e Ω b (centerExtend γ) *ᵥ w) (logIndex e i 1) = _
    rw [analytic_log,hs,gridPeriodPair quasi]
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,(hl i).1,(hl i).2]
    have h : b i 1 * (x.1.1.val : ℂ) = k i * Sum.elim t t' i := by
      cases i <;> simp [k,gridPeriodCount,b,pureExtend,twistLiftColumns,mul_comm]
    change (N:ℂ) * (b i 1 * _ + (quasi (1,0) * _ + quasi (0,1) * _)) = _
    rw [← h]
    field_simp
    <;> ring

#print axioms gridPeriodLog
end
end Q484.Height.ComplexFactor
