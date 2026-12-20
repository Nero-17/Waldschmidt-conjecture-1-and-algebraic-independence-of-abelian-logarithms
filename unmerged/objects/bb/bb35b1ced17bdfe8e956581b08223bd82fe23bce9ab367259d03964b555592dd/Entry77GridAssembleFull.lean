import Q484.Katz.Entry77GridAssemblePrice
import Q484.Katz.Entry77GridShiftColumn
namespace Q484.Katz
open Q484.JointCrystal Q484.Height.ComplexFactor Q484.HeightFull Q484.Crystal Q484.CrystalFull
open Q484.HeightGrid Q484.Height Q484.Height.MarkedProjection Q484.Height.SigmaPeriods
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
variable {L M : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field M] [Algebra L M]
    [Algebra M ℂ] [DecidableEq M] {n d : ℕ} [NeZero n]
    {E₀ E₁ : WeierstrassCurve L}
local notation "G" => Multiplicative (Fin (d+1) → ZMod n)
variable {E : WeierstrassCurve L}
local notation "T" => Fin 2 → ZMod n
def Entry77GridRow (a : Entry77GridReadout L M E) (n : ℕ) [NeZero n] (A : ℝ) (den k : ℕ) : Prop :=
  ∃ B W W' : (Fin 2 → ZMod n) → M,
    (∀ t, t ≠ 0 →
      let z := entry77GridPairValue a.frame 0 t
      let u := entry77GridPairValue a.frame 1 t
      algebraMap M ℂ (B t) = u - a.data.ζ z ∧ algebraMap M ℂ (W t) = a.data.X z ∧
        algebraMap M ℂ (W' t) = a.data.Y z ∧ a.data.S z ≠ 0) ∧
    (∀ (σ : M →+* ℂ) t, ‖σ (B t)‖ ≤ Real.exp (A*(1+Real.log n)) ∧
      ‖σ (W t)‖ ≤ Real.exp (A*(1+Real.log n)) ∧ ‖σ (W' t)‖ ≤ Real.exp (A*(1+Real.log n))) ∧
    ∀ t, IsIntegral ℤ ((((den*n)^k : ℕ):M)*B t) ∧ IsIntegral ℤ ((((den*n)^k : ℕ):M)*W t) ∧
      IsIntegral ℤ ((((den*n)^k : ℕ):M)*W' t)

theorem entry77GridAssembleFull [CharZero M] (index : Fin d ≃ Letter Unit)
    (a₀ : Entry77GridReadout L M E₀) (a₁ : Entry77GridReadout L M E₁)
    (A : Option Unit → ℝ) (den k : Option Unit → ℕ)
    (hA : ∀ i, 0 ≤ A i) (hd : ∀ i, 0 < den i)
    (row₀ : Entry77GridRow a₀ n (A none) (den none) (k none))
    (row₁ : Entry77GridRow a₁ n (A (some ())) (den (some ())) (k (some ()))) :
    let B' := entry77GridCommonBound A n
    let z := entry77GridCommonDen den k n
    ∃ w : G → Values (F:=M) Entry77Labels,
    (∀ x : G, x.toAdd ∉ entry77GridSmall index n →
      GridManyValues (algebraMap M ℂ) (w x) (periodForms (manyPairIndex index)
        (manyPairPeriod index a₀.frame (fun _ => a₁.frame)) (fun _ => false))
        (entry77GridReadoutCharts a₀ a₁) (entry77GridArg x)) ∧

    1 ≤ B' ∧ 0 < z ∧
    (∀ (σ : M →+* ℂ) y, ‖σ (w y).X‖ ≤ (B':ℝ)) ∧
    (∀ (σ : M →+* ℂ) y i, ‖σ ((w y).W i)‖ ≤ (B':ℝ)) ∧
    (∀ (σ : M →+* ℂ) y i, ‖σ ((w y).W' i)‖ ≤ (B':ℝ)) ∧
    (∀ (σ : M →+* ℂ) y i, ‖σ ((w y).B i)‖ ≤ (B':ℝ)) ∧
    (∀ y, IsIntegral ℤ ((z:M)*(w y).X)) ∧
    (∀ y i, IsIntegral ℤ ((z:M)*(w y).W i)) ∧
    (∀ y i, IsIntegral ℤ ((z:M)*(w y).W' i)) ∧
    (∀ y i, IsIntegral ℤ ((z:M)*(w y).B i))
    := by
  intro B' z
  obtain ⟨B₀,W₀,Y₀,h₀,p₀,d₀⟩ := row₀
  obtain ⟨B₁,W₁,Y₁,h₁,p₁,d₁⟩ := row₁
  let join := fun (f g : (Fin 2 → ZMod n) → M) (x : G) (i : Entry77Axes) =>
    i.1.elim f (fun _ => g) (entry77GridColumn index x.toAdd i)
  let f := periodForms (manyPairIndex index) (manyPairPeriod index a₀.frame (fun _ => a₁.frame))
    (fun _ => false)
  let C := entry77GridReadoutCharts a₀ a₁
  have eq (x : G) (h : x.toAdd ∉ entry77GridSmall index n) (i : Entry77Axes) :
      algebraMap M ℂ (join B₀ B₁ x i) = f.t i (entry77GridArg x) - (C i).ζ (f.z i (entry77GridArg x)) ∧
      algebraMap M ℂ (join W₀ W₁ x i) = (C i).X (f.z i (entry77GridArg x)) ∧
      algebraMap M ℂ (join Y₀ Y₁ x i) = (C i).Y (f.z i (entry77GridArg x)) ∧
      (C i).S (f.z i (entry77GridArg x)) ≠ 0 := by
    have ne : entry77GridColumn index x.toAdd i ≠ 0 := by
      obtain ⟨r,hr⟩ := entry77GridSmall_keep index n h i
      exact fun e => hr (congrFun e r)
    have pair := entry77GridShiftColumn index a₀.frame (fun _ => a₁.frame) x i
    unfold f
    rw [pair.1,pair.2]
    rcases i with ⟨_|⟨⟩,j⟩
    · exact h₀ _ ne
    · exact h₁ _ ne
  refine ⟨_,entry77GridAssemble index a₀ a₁ (entry77GridScalarX M) (join B₀ B₁)
    (join W₀ W₁) (join Y₀ Y₁) (entry77GridScalarX_spec index a₀.frame (fun _ => a₁.frame) _)
    (fun x h i => (eq x h i).1) (fun x h i => (eq x h i).2.1)
    (fun x h i => (eq x h i).2.2.1) (fun x h i => (eq x h i).2.2.2),?_⟩
  refine entry77GridAssemblePrice _ _ _ A den k hA hd ?_ ?_
  · rintro σ x ⟨_|⟨⟩,j⟩
    · exact p₀ σ _
    · exact p₁ σ _
  · rintro x ⟨_|⟨⟩,j⟩
    · exact d₀ _
    · exact d₁ _
#print axioms entry77GridAssembleFull
end
end Q484.Katz
