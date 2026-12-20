import Q484.JointCrystal.CenterUniformCost
namespace Q484.JointCrystal
open NumberField Q484.Local Q484.MovingCompare
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {F S I D J A : Type} [Field F] [NumberField F]
    [AddCommGroup I] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A] [AddCommGroup A]
    [Fintype S] (P : Type) [Fintype P] [DecidableEq P] [Nonempty P]
    (N g C c q : ℕ) (embed : (J → A) ↪ I) (recv : Finset (FinitePlace F))
    (m exponent : ℕ) (R : ℝ)
local notation "Y" => D × Multiplicative I
theorem centerUniformHalf (letters : S → Matrix (Y) (Y) F)
    (bits B : ℕ) (W : ℝ) (hW : 1 ≤ W)
    (hf : ∀ v : FinitePlace F, ∀ s x y, v ((2:F)^bits * letters s x y) ≤ 1)
    (ha : ∀ v : InfinitePlace F, ∀ s x y, ‖v.embedding (letters s x y)‖ ≤ W)
    (hz : ∀ s (x y : Y), x.2 ≠ y.2 → letters s x y = 0)
    (hb : ballThreshold F + Fintype.card P * (bits * Real.log 2 + Real.log W) ≤ B * Real.log 2)
    (h₁ : (bits * Real.log 2 + Real.log W) / Real.log 2 ≤ m*R^(exponent+72))
    (h₂ : (B:ℝ) ≤ m*R^(exponent+72)) :
    Nonempty (CurveHalf P N g C c q embed recv m exponent R letters) := by
  obtain ⟨f,hf₀,fin,cost⟩ := centerUniformCost (F:=F) bits W hW
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw := Real.log_nonneg hW
  have finiteB (v : FinitePlace F) (s : Option S) (x y : Y) :
      v (Option.elim s 1 letters x y) ≤ Real.exp (f v) := by
    cases s with
    | none =>
      change v ((1 : Matrix (Y) (Y) F) x y) ≤ _
      rw [Matrix.one_apply]
      split
      · rw [map_one]; exact Real.one_le_exp_iff.mpr (hf₀ v)
      · rw [map_zero]; exact (Real.exp_pos _).le
    | some s => exact fin v _ (hf v s x y)
  have archB (v : InfinitePlace F) (s : Option S) (x y : Y) :
      ‖v.embedding (Option.elim s 1 letters x y)‖ ≤ Real.exp (Real.log W) := by
    rw [Real.exp_log (zero_lt_one.trans_le hW)]
    cases s with
    | none =>
      change ‖v.embedding ((1 : Matrix (Y) (Y) F) x y)‖ ≤ _
      rw [Matrix.one_apply]
      split <;> simp [hW,zero_le_one.trans hW]
    | some s => exact ha v s x y
  refine ⟨{
    loci := fun _ _ => ∅
    hbad := by intros; simp
    accept := fun _ _ => True
    arch := fun _ _ => True
    good := fun _ _ _ => True
    ha := by intros; simp
    hw := by intros; simp
    other := by intros; simp
    B := B
    H := bits * Real.log 2 + Real.log W
    hh := by positivity
    hb := hb
    row := ?_
    block := ?_
    aa := fun _ => Real.log W / Real.log 2
    aMax := Real.log W / Real.log 2
    Hbudget := (bits * Real.log 2 + Real.log W) / Real.log 2
    haa := fun _ => div_nonneg hw hp.le
    hmax := fun _ => le_rfl
    harch := ?_
    hfin := ?_
    hpos := div_nonneg hw hp.le
    h₁ := (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hp.le).trans h₁
    h₂ := h₂
    h₃ := h₁ }⟩
  · intro i
    refine ⟨f,fun _ => Real.log W,hf₀,fun _ => hw,?_,?_,cost⟩
    · rintro v _ ⟨s,k,r,rfl⟩
      exact finiteB v s _ _
    · rintro v _ ⟨s,k,r,rfl⟩
      exact archB v s _ _
  · intro s x y h
    cases s with
    | none => exact Matrix.one_apply_ne (fun e => h (congrArg Prod.snd e))
    | some s => exact hz s x y h
  · intro v s i _ k r
    rw [centerBinaryBound]
    exact archB v s _ _
  · intro _ _ _ _
    refine ⟨fun v => f v / Real.log 2,fun v => div_nonneg (hf₀ v) hp.le,?_,?_⟩
    · intro s
      rw [centerBinaryCost]
      exact div_le_div_of_nonneg_right (cost s) hp.le
    · intro v s i _ k r
      rw [centerBinaryBound]
      exact finiteB v s _ _
#print axioms centerUniformHalf
end
end Q484.JointCrystal
