import Q484.Katz.Entry77JetTargetSeries
import Q484.Katz.Entry77JetTarget

namespace Q484.Katz
open Q484.Height.MarkedProjection Q484.HeightFull MvPolynomial Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {F K L : Type} [Field F] [NormedField K] [CharZero K] [Field L] [Algebra L F] {d : ℕ}
def entry77JetSlot (i : Entry77Axes) (r : Fin 3) : Entry77Vars :=
  ((),some (.inr (.inl (i,match i.1 with | none => entry77JetOrder.symm r | some _ => r))))

def entry77JetVelocity (a : Frame Entry77Labels L) (i : Entry77Axes) (b : Fin 2) :
    MvPolynomial Entry77Aug F :=
  let u := ![algebraMap L F (a.z i),algebraMap L F (a.t i)]
  match i.1 with
  | none => C (u b)
  | some _ => ∑ k, X (.inr (b,k)) * C (u k)

def entry77JetTargetField (g₂ : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L)
    (j : Fin d) : Entry77Aug → MvPolynomial Entry77Aug F
  | .inr _ => 0
  | .inl (_,none) => 0
  | .inl (_,some (.inl _)) => C (algebraMap L F (a j).scalar)
  | .inl (_,some (.inr (.inl (i,r)))) =>
    let s := match i.1 with | none => entry77JetOrder r | some _ => r
    let u := entry77JetVelocity (F:=F) (a j) i
    let w := fun t => X (Sum.inl (entry77JetSlot i t) : Entry77Aug)
    if s = 0 then w 1 * u 0
    else if s = 1 then (6 * w 0 ^ 2 - C (algebraMap L F (g₂ i)/2)) * u 0
    else w 0 * u 0 + u 1
  | .inl (_,some (.inr (.inr (⟨_,i⟩,_)))) => Empty.elim i

def entry77JetTargetInitial (v : Values (F:=F) Entry77Labels) : Entry77Vars → F
  | (_,none) => 1
  | (_,some (.inl _)) => v.X
  | (_,some (.inr (.inl (i,r)))) =>
    ![v.W i,v.W' i,v.B i] (match i.1 with | none => entry77JetOrder r | some _ => r)
  | (_,some (.inr (.inr (⟨_,i⟩,_)))) => Empty.elim i

def entry77JetTargetPoly (v : Values (F:=F) Entry77Labels)
    (g₂ : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L)
    (q : MvPolynomial Entry77Vars F) (k : Fin d → ℕ) : MvPolynomial (Fin 2 × Fin 2) F :=
  entry77JetPolynomial (entry77JetTargetField g₂ a) (entry77JetTargetInitial v) q k

variable (σ : F →+* K) (v : Values (F:=F) Entry77Labels)
    (g₂ : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L) (B : Matrix (Fin 2) (Fin 2) K)

theorem entry77JetTarget_initial (t : Entry77Vars) :
    MvPowerSeries.constantCoeff (entry77JetTargetSeries σ v g₂ a B t) =
    σ (entry77JetTargetInitial v t) := by
  rcases t with ⟨⟨⟩,_|(_|⟨⟨_|⟨⟩,i⟩,r⟩|⟨⟨_,j⟩,_⟩)⟩
  · simp [entry77JetTargetSeries,entry77JetSeries,entry77JetTargetInitial]
  · simp [entry77JetTargetSeries,entry77JetSeries,entry77JetTargetInitial]
  · simp only [entry77JetTargetSeries,entry77JetSeries,entry77JetAxes,entry77JetTargetInitial,
      (Q484.CrystalFull.jetAtPoint_spec _ _ _).1]
    fin_cases r <;> rfl
  · simp only [entry77JetTargetSeries,entry77JetTargetInitial,(Q484.CrystalFull.jetAtPoint_spec _ _ _).1]
    fin_cases r <;> rfl
  · exact Empty.elim j

#print axioms entry77JetTarget_initial
end
end Q484.Katz
