import Q484.JointCrystal.ManyNodeReceiveRows
import Q484.JointCrystal.ManyNodeDoubleShiftGeometry
import Q484.JointCrystal.CurveBoxChartDecode
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Height.MarkedProjection Q484.Crystal WeierstrassCurve.Affine Finset
open scoped Classical
set_option maxHeartbeats 2900000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {I F K L Z A₀ A₁ : Type} [LinearOrder I] [Fintype I] [Field F] [CharZero F]
    [Field K] [Algebra K F] [NormedField L] [AddCommGroup Z] [AddCommGroup A₀] [AddCommGroup A₁]
    {d N : ℕ} [NeZero N] {J : I → Type} [∀ i, Fintype (J i)]
local notation "Vec" => (Fin 2 → ZMod N)
local notation "Blk" => CurveBoxBlock I
local notation "Grid" => (Fin d → ZMod N)
local notation "Idx" => I ⊕ (Bool × Fin 2)

def manyNodeReceiveBlock (I : Type) : Idx ≃ Blk where
  toFun
    | .inl i => .inl i
    | .inr (false,j) => .inr (.inr j)
    | .inr (true,j) => .inr (.inl j)
  invFun
    | .inl i => .inl i
    | .inr (.inr j) => .inr (false,j)
    | .inr (.inl j) => .inr (true,j)
  left_inv := by rintro (i|⟨_|_,j⟩) <;> rfl
  right_inv := by rintro (i|j|j) <;> rfl

def ManyNodeCurveSlice {T : Type} [Fintype T] {W : WeierstrassCurve.Affine K}
    (σ : F →+* L) (p : ℕ) (C : ℝ)
    (P : Vec → Point (W.baseChange F)) (D : T → Point (W.baseChange F)) : Prop :=
  ∃ bad : Finset Vec, bad.card ≤ 1 + 15 * Fintype.card T ∧
    ∀ z ∉ bad, ‖σ (markedX (P z))‖ ≤ (p:ℝ)^12 ∧ ‖σ (markedY (P z))‖ ≤ Real.exp (4*C) ∧
      ∀ j, ‖σ ((markedX (P z) - markedX (D j))⁻¹)‖ ≤ Real.exp (4*C)

theorem manyNodeReceiveDouble [DecidableEq F] (idx : Fin d ≃ Col I (PairIndex I))
    (P Q : Z) (hQ : N • Q = P) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N) (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (base : I → Z →+ A₁)
    (proj : ∀ z : killedBy N Z, ∀ i, base i z.val = (β₁.symm ((basis z).1 i)).val)
    (W₀ W₁ : WeierstrassCurve.Affine K) (mark : ∀ i, J i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange F)) (φ₁ : A₁ → Point (W₁.baseChange F))
    (vec : ZMod N → Z → (Fin 2 → A₀) → (Fin 2 → A₁) → Idx → F)
    (tor : ZMod N → Z → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Labels J i → F)
    (σ : F →+* L) (p : ℕ) (C : ℝ)
    (fixed : ManyNodeCurveSlice (W:=W₀) σ p C (fun z => φ₀ (curveBoxTorsion β₀ z)) (fun j : Empty => j.elim))
    (moving : ManyNodeCurveSlice (W:=W₁) σ p C (fun z => φ₁ (curveBoxTorsion β₁ z)) (fun j : Empty => j.elim))
    (marked : ∀ i r, ManyNodeCurveSlice (W:=W₁) σ p C
      (fun z => φ₁ (curveBoxMarkedPoint β₁ (fun i => base i Q) i r z)) (fun j => φ₁ (mark i j))) :
    let a := manyNodeDoubleRows P Q hQ basis β₀ β₁ idx
      (manyNodeDoublePhysical W₀ W₁ (fun z i => base i z) mark φ₀ φ₁ vec tor)
    ∀ i r, ∃ cut : Finset Vec, cut.card ≤ 1+15*∑ i, Fintype.card (J i) ∧
      ∀ y, y (idx.symm .scalar) = r → curveBoxPair idx (manyNodeReceiveBlock I i) y ∉ cut →
      ‖σ ((a y).W i)‖ ≤ (p:ℝ)^12 ∧ ‖σ ((a y).W' i)‖ ≤ Real.exp (4*C) ∧
      ∀ j, ‖σ (((a y).W i - (a y).U i j)⁻¹)‖ ≤ Real.exp (4*C) := by
  intro a
  have ex (W : WeierstrassCurve.Affine K) (R : Point (W.baseChange F)) :
      SigmaPeriods.gridAffineX W R = markedX R := by cases R <;> rfl
  have ey (W : WeierstrassCurve.Affine K) (R : Point (W.baseChange F)) :
      SigmaPeriods.gridAffineY W R = markedY R := by cases R <;> rfl
  rintro (i|⟨_|_,j⟩) r
  · obtain ⟨cut,hc,run⟩ := marked i r
    refine ⟨cut,hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (single_le_sum (f:=fun i => Fintype.card (J i)) (fun _ _ => Nat.zero_le _) (mem_univ i))) _),?_⟩
    intro y hy hz
    have eq := curveBoxDecode_marked P Q hQ idx basis β₀ β₁ base proj y i
    rw [hy] at eq
    change ‖σ (SigmaPeriods.gridAffineX W₁ (φ₁ (base i _)))‖ ≤ _ ∧
      ‖σ (SigmaPeriods.gridAffineY W₁ (φ₁ (base i _)))‖ ≤ _ ∧
      ∀ k : J i, ‖σ ((SigmaPeriods.gridAffineX W₁ (φ₁ (base i _)) -
        SigmaPeriods.gridAffineX W₁ (φ₁ (mark i k)))⁻¹)‖ ≤ _
    simp only [eq,ex,ey]
    exact run _ hz
  · obtain ⟨cut,hc,run⟩ := fixed
    refine ⟨cut,hc.trans (by simp),?_⟩
    intro y _ hz
    have h := run (curveBoxPair idx (.inr (.inr j)) y) hz
    simp only [← ex W₀,← ey W₀] at h
    exact ⟨h.1,h.2.1,fun k => Empty.elim k⟩
  · obtain ⟨cut,hc,run⟩ := moving
    refine ⟨cut,hc.trans (by simp),?_⟩
    intro y _ hz
    have h := run (curveBoxPair idx (.inr (.inl j)) y) hz
    simp only [← ex W₁,← ey W₁] at h
    exact ⟨h.1,h.2.1,fun k => Empty.elim k⟩
#print axioms manyNodeReceiveDouble
end Q484.JointCrystal
