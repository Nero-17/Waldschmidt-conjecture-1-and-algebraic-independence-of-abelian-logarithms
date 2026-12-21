import Q484.Katz.Entry77JetPoint

namespace Q484.Katz
open Q484.Height.MarkedProjection Q484.HeightFull Q484.CrystalFull Matrix
open scoped Classical
noncomputable section
variable {F K L : Type} [Field F] [NormedField K] [CharZero K] [Field L] [Algebra L F] {d : ℕ}

def entry77JetTargetSeries (σ : F →+* K) (v : Values (F:=F) Entry77Labels)
    (g₂ : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L) (B : Matrix (Fin 2) (Fin 2) K) :
    Entry77Vars → MvPowerSeries (Fin d) K
  | (_,some (.inr (.inl ((some _,i),r)))) =>
    Q484.CrystalFull.jetAtPoint ![σ (v.W (some (),i)),σ (v.W' (some (),i)),σ (v.B (some (),i))]
      (σ (algebraMap L F (g₂ (some (),i)))/2)
      (fun j => B *ᵥ ![σ (algebraMap L F ((a j).z (some (),i))),
        σ (algebraMap L F ((a j).t (some (),i)))]) r
  | j => entry77JetSeries σ v g₂ a j

theorem entry77JetTarget_fixed (σ : F →+* K) (v : Values (F:=F) Entry77Labels)
    (g₂ : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L) (B : Matrix (Fin 2) (Fin 2) K) :
    entry77FixedPoint (entry77JetTargetSeries σ v g₂ a B) =
      entry77FixedPoint (entry77JetSeries σ v g₂ a) := by
  funext i
  rcases i with _|(_|⟨i,j⟩) <;> rfl
#print axioms entry77JetTarget_fixed
end
end Q484.Katz
