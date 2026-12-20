import Q484.SingleCrystal.ChainGeometricRows
import Q484.AddChange.Union
import Q484.AddChange.LetterSum
import Q484.AddChange.LetterEnvelope
import Q484.Arch.ShiftedJet
import Q484.PositiveSection.LetterGoodArchCost

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.JointCrystal
open Q484.Geometry Q484.Smooth Q484.Readout Q484.Local Q484.Arch Q484.AddChange
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

theorem curveVariableRows {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    {M : Type} [Fintype M] (Q : M → fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    {W I : Type} [DecidableEq I] {l : ℕ} (S : Finset (Fin l → ℕ))
    (mark : W → M) (src : M → I → FullGrid (Fin n) N)
    (den : M → FullGrid (Fin n) N → Ideal (𝓞 L))
    (A : M → FullGrid (Fin n) N → InfinitePlace L → ℝ) (bits D a b₀ J m₀ : ℕ)
    {B δ₀ r M₁ Hf Ha : ℝ} (hb : 0 < b₀) (hr : 0 < r) (hr' : r ≤ 1)
    (hM : 1 ≤ M₁) (hB : 0 ≤ B) (hI : ∀ u x, den u x ≠ ⊥)
    (hf : ∀ u x, normalizedLogNorm (den u x) ≤ Hf)
    (ha : ∀ u x v, 0 ≤ A u x v) (hc : ∀ u x, coefficientCost ∅ (fun _ => 0) (A u x) ≤ Ha)
    (hh : ∀ u x (v : InfinitePlace L), rowHeight C (Q u) label x v.embedding ≤ 2 * Real.exp (A u x v))
    (δ : W → ℂ) (hδ : ∀ w, ‖δ w‖ ≤ δ₀) :
    let Y := ↥S × Multiplicative I
    let idx : Y ≃ I × ↥S := (Equiv.prodComm _ _).trans
      (Equiv.prodCongr Multiplicative.toAdd (Equiv.refl _))
    ∀ (letters : W → Matrix Y Y L),
    (∀ w, ∃ coeff, letters w = shiftedJet S idx 1 coeff) →
    (∀ w y z, IdealClears (letterIdeal (den (mark w) (src (mark w) (idx y).1)) bits D a b₀ J) (letters w y z)) →
    (∀ w (ψ : L →+* ℂ) y z, ‖ψ (letters w y z)‖ ≤
        (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
          (B * Real.exp ‖δ w‖ + 2 / (2 : ℝ)^bits)) *
        ((rowHeight C (Q (mark w)) label (src (mark w) (idx y).1) ψ * 2 ^ n)^D /
          rowGridRadius C (Q (mark w)) label (src (mark w) (idx y).1) ψ r M₁ m₀ ^ J)) →
    (∀ i : I, jointEnvelope (K := L)
      (fun z => ∃ (u : Option W) (k t : ↥S), Option.elim u 1 letters (k,Multiplicative.ofAdd i)
        (t,Multiplicative.ofAdd i) = z)
      (Fintype.card M * letterCost bits D a b₀ J n (Fintype.card (Unit ⊕ (Option (Fin n) × ρ))) m₀ B δ₀ r M₁ Hf Ha)) ∧
    (∀ (u : Option W) (i j : Y), i.2 ≠ j.2 → Option.elim u 1 letters i j = 0) ∧
    ∀ (X : ℝ), 0 ≤ X →
    let aMax := (letterArchCost D J bits n (Fintype.card (Unit ⊕ (Option (Fin n) × ρ)))
      m₀ B δ₀ r M₁ + ((D : ℝ) + J * m₀) * X) / Real.log 2
    0 ≤ aMax ∧ ∀ (v : InfinitePlace L) (u : Option W) (i : I),
      (∀ a, rowHeight C (Q a) label (src a i) v.embedding ≤ 2 * Real.exp X) → ∀ k t,
      ‖v.embedding (Option.elim u 1 letters (k,Multiplicative.ofAdd i) (t,Multiplicative.ofAdd i))‖ ≤
        (2:ℝ)^aMax := by
  intro Y idx letters hjet clear bound
  constructor
  · intro i
    apply curveRowWithIdentity
    let family := fun a z => ∃ w k t, mark w = a ∧ letters w (k,Multiplicative.ofAdd i)
      (t,Multiplicative.ofAdd i) = z
    have env (j : M) : jointEnvelope (family j)
        (letterCost bits D a b₀ J n (Fintype.card (Unit ⊕ (Option (Fin n) × ρ))) m₀ B δ₀ r M₁ Hf Ha) := by
      apply letterEnvelope C (Q j) label (src j i) (den j (src j i)) (A j (src j i)) bits D a b₀ J m₀
        hb hr hr' hM hB (hI j _) (hf j _) (ha j _) (hc j _) (hh j _)
      · rintro _ ⟨w,k,t,rfl,rfl⟩
        exact clear w (k,Multiplicative.ofAdd i) (t,Multiplicative.ofAdd i)
      · rintro ψ _ ⟨w,k,t,rfl,rfl⟩
        exact ⟨δ w,hδ w,bound w ψ (k,Multiplicative.ofAdd i) (t,Multiplicative.ofAdd i)⟩
    refine (jointEnvelope_union env Finset.univ).mono ?_ (by simp)
    rintro _ ⟨w,k,t,rfl⟩
    exact ⟨mark w,Finset.mem_univ _,w,k,t,rfl,rfl⟩
  constructor
  · rintro (_|w) i j hij
    · exact Matrix.one_apply_ne (fun he => hij (congrArg Prod.snd he))
    · change letters w i j = 0
      obtain ⟨coeff,he⟩ := hjet w
      rw [he,shiftedJet,Matrix.of_apply,if_neg]
      exact fun h => hij (Multiplicative.toAdd.injective h.1)

  intro X hX aMax
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hpos : 0 ≤ aMax := div_nonneg (add_nonneg
    (letterArchCost_nonneg D J bits n _ m₀ B δ₀ r M₁ hB hr hr' hM)
    (mul_nonneg (by positivity) hX)) hl.le
  refine ⟨hpos,?_⟩
  rintro v (_|w) i hheight k t
  · have h1 := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hpos
    change ‖v.embedding ((1 : Matrix Y Y L) _ _)‖ ≤ _
    rw [Matrix.one_apply]
    split
    · simpa using h1
    · simp only [map_zero,norm_zero]; exact zero_le_one.trans h1
  · unfold aMax
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_div_cancel₀ _ hl.ne']
    exact (bound w v.embedding (k,Multiplicative.ofAdd i) (t,Multiplicative.ofAdd i)).trans
      (letterArch C (Q (mark w)) label (src (mark w) i) v.embedding D J bits m₀ hX (hheight (mark w)) hr hr' hM hB (hδ w))

end Q484.JointCrystal

