import Q484.AddChange.LetterFamily
import Q484.Readout.CommonCharacter

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Readout
open Q484.Geometry Q484.Smooth Q484.Local Q484.AddChange
set_option maxHeartbeats 3000000

theorem commonFamily {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n N d : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    {F Y : Type} [Fintype Y] [DecidableEq Y]
    (I : FullGrid (Fin n) N → Ideal (𝓞 L))
    (A : FullGrid (Fin n) N → InfinitePlace L → ℝ) (bits D a b₀ J m₀ : ℕ)
    {B δ₀ r M₁ Hf Ha : ℝ} (hb : 0 < b₀) (hr : 0 < r) (hr' : r ≤ 1)
    (hM : 1 ≤ M₁) (hB : 0 ≤ B) (hI : ∀ x, I x ≠ ⊥)
    (hf : ∀ x, normalizedLogNorm (I x) ≤ Hf)
    (ha : ∀ x v, 0 ≤ A x v) (hc : ∀ x, coefficientCost ∅ (fun _ => 0) (A x) ≤ Ha)
    (hh : ∀ x (v : InfinitePlace L), rowHeight C Q label x v.embedding ≤ 2 * Real.exp (A x v))
    (S : Finset (Fin d → ℕ)) (idx : Y ≃ FullGrid (Fin n) N × ↥S)
    (imag : L)
    (z : FullGrid (Fin n) N → (L →+* ℂ) → (Fin d → ℂ) → Unit ⊕ (Option (Fin n) × ρ) → ℂ)
    (δ : F → ℂ) (hδ : ∀ w, ‖δ w‖ ≤ δ₀)
    (bound : F → ℝ) (hle : ∀ w, bound w ≤ B)
    (extra : F → Matrix Y Y L → Prop) :
    let rad := fun x ψ => rowGridRadius C Q label x ψ r M₁ m₀
    (∀ w, ∃ U : Matrix Y Y L,
      jetPresentation S idx 1 imag bits D rad z U ∧
      (∀ y x, IdealClears (letterIdeal (I (idx y).1) bits D a b₀ J) (U y x)) ∧
      (∀ (ψ : L →+* ℂ) y x, ‖ψ (U y x)‖ ≤
        (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
          (bound w * Real.exp ‖δ w‖ + 2 / (2 : ℝ)^bits)) *
        ((rowHeight C Q label (idx y).1 ψ * 2 ^ n)^D / rad (idx y).1 ψ ^ J)) ∧
      extra w U) →
    ∃ U : F → Matrix Y Y L,
      (∀ w, jetPresentation S idx 1 imag bits D rad z (U w) ∧
        (∀ y x, IdealClears (letterIdeal (I (idx y).1) bits D a b₀ J) (U w y x)) ∧
        extra w (U w)) ∧
      ∀ x, jointEnvelope (K := L)
        (fun q => ∃ w y z, (idx y).1 = x ∧ U w y z = q)
        (letterCost bits D a b₀ J n (Fintype.card (Unit ⊕ (Option (Fin n) × ρ)))
          m₀ B δ₀ r M₁ Hf Ha) := by
  intro rad h
  refine letterFamily C Q label I A bits D a b₀ J m₀ hb hr hr' hM hB hI hf ha hc hh
    (fun _ y => (idx y).1) δ hδ
    (fun w U => jetPresentation S idx 1 imag bits D rad z U ∧
      (∀ y x, IdealClears (letterIdeal (I (idx y).1) bits D a b₀ J) (U y x)) ∧ extra w U) ?_
  intro w
  obtain ⟨U,hjet,hclear,hbound,hex⟩ := h w
  refine ⟨U,hclear,?_,hjet,hclear,hex⟩
  intro ψ y x
  have hpos := rowGridRadius_pos C Q label (idx y).1 ψ r M₁ m₀ hr hM
  have ht : 0 ≤ rowHeight C Q label (idx y).1 ψ :=
    (by norm_num : (0 : ℝ) ≤ 2).trans (two_le_rowHeight C Q label _ _)
  apply (hbound ψ y x).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (hle w) (Real.exp_pos _).le) le_rfl) (by positivity))
    (by positivity)

end Q484.Readout

