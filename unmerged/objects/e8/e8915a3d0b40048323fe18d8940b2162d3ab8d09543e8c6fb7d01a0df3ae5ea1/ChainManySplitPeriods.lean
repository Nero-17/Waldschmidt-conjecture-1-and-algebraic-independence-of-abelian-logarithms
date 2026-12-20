import Q484.JointCrystal.ManyNodeSplitMap
namespace Q484.JointCrystal
open Matrix Q484.Height Q484.Crystal Q484.Height.ComplexFactor Q484.FourierCut
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option quotPrecheck false
variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d : ℕ}
    (f : Col I (PairIndex I) ≃ Fin d) (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ)

def manyNodeSplitOmega (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ) :
    I ⊕ (Bool × Fin 2) → Matrix (Fin 2) (Fin 2) ℂ :=
  Sum.elim (fun _ => Ω) (fun a => if a.1 then Ω else Ω₀)

local notation "e" => ((modeColumns I).trans f)
local notation "P" => (manyNodeSplitPeriods f Ω₀ Ω b γ)
local notation "D" => (manyNodeSplitOmega (I := I) Ω₀ Ω)

private def splitRow (k : Fin d) := match f.symm k with
  | .fixed _ _ => Ω₀
  | _ => Ω

private theorem splitEntry (k j : Fin d) :
    P k j = analyticMatrix e (splitRow f Ω₀ Ω k) (pureExtend b) (centerExtend γ) k j := by
  simp only [manyNodeSplitPeriods, Matrix.of_apply,splitRow]
  cases f.symm k <;> rfl

private theorem splitLog (i : I ⊕ (Bool × Fin 2)) (r : Fin 2) :
    splitRow f Ω₀ Ω (logIndex e i r) = D i := by
  rcases i with i | ⟨a,j⟩
  · simp [splitRow,logIndex,modeColumns,manyNodeSplitOmega]
  · cases a <;> simp [splitRow,logIndex,modeColumns,manyNodeSplitOmega]

theorem manyNodeSplitTor : modeTorColumns P e := by
  intro i j k
  rw [splitEntry]
  exact analytic_torus e _ (pureExtend b) (centerExtend γ) i j k

theorem manyNodeSplitColumns (i : I ⊕ (Bool × Fin 2)) (r : Fin 2) (k : Fin d) :
    P k (logIndex e i r) =
      (if k = logIndex e i 0 then D i 0 r else 0) +
      (if k = logIndex e i 1 then D i 1 r else 0) := by
  rw [splitEntry,analytic_period]
  split_ifs <;> simp_all only [splitLog]

theorem manyNodeSplitUnit (h₀ : Ω₀.det = modeTau) (hΩ : Ω.det = modeTau) :
    IsUnit (P).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  have he (k : Fin d) :
      (analyticMatrix e (splitRow f Ω₀ Ω k) (pureExtend b) (centerExtend γ) *ᵥ x) k =
      (analyticMatrix e (splitRow f Ω₀ Ω k) (pureExtend b) (centerExtend γ) *ᵥ y) k := by
    simpa only [Matrix.mulVec,dotProduct,splitEntry] using congrFun h k
  have hs : x (e none) = y (e none) := by
    have hh := he (e none)
    rw [analytic_apply,analytic_apply] at hh
    exact hh
  funext k
  obtain ⟨_|(⟨i,r⟩|⟨i,j⟩),rfl⟩ := (e).surjective k
  · exact hs
  · have v : D i *ᵥ (fun t => x (logIndex e i t)) =
        D i *ᵥ (fun t => y (logIndex e i t)) := by
      funext t
      have hh := he (logIndex e i t)
      rw [splitLog,analytic_log,analytic_log,hs] at hh
      exact add_left_cancel hh
    have hd : (D i).det = modeTau := by
      rcases i with i | ⟨a,j⟩
      · exact hΩ
      · cases a
        · exact h₀
        · exact hΩ
    exact congrFun (Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det (D i)).mpr (hd.symm ▸ isUnit_iff_ne_zero.mpr tau_ne)) v) r
  · have hh := he (centerIndex e i j)
    rw [analytic_center,analytic_center,hs] at hh
    exact mul_left_cancel₀ tau_ne (add_left_cancel hh)

#print axioms manyNodeSplitUnit
#print axioms manyNodeSplitTor
#print axioms manyNodeSplitColumns
end
end Q484.JointCrystal

