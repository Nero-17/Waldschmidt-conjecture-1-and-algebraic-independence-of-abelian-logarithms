import Q484.PositiveSection.LetterFiniteBudget
import Q484.PositiveSection.LetterGoodFiniteRatio
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.JointCrystal
open Q484.PositiveSection Module
open Q484.Local Q484.Geometry Q484.Readout Q484.Smooth Q484.Division Q484.AddChange NumberField

set_option maxHeartbeats 1800000 in
theorem curveFiniteRows {K F I D S : Type} [Fintype I] [DecidableEq I] [DecidableEq D] [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) (Q : fieldRows E.total F)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (hn : ¬p ∣ N)
    (raw : S → Matrix (D × Multiplicative I) (D × Multiplicative I) F) (good : FinitePlace F → I → Prop)
    (src : I → FullGrid (Fin n) N)
    (den : FullGrid (Fin n) N → Ideal (𝓞 F))
    (hden : ∀ x, maximalRow C Q label x (den x))
    {bits d a b₀ J e : ℕ} (hb : 0 < b₀)
    (clear : ∀ u i k r, IdealClears (letterIdeal (den (src i)) bits d a b₀ J)
      (raw u (k,Multiplicative.ofAdd i) (r,Multiplicative.ofAdd i)))
    (g : FinitePlace F → ℝ) (G : ℝ) (hg : ∀ v, 0 ≤ g v)
    (hc : ∀ q, coefficientCost q g (fun _ => 0) ≤ G)
    (m₀ : ℕ) (B δ r M₁ Hf Ha X : ℝ)
    (hB : 0 ≤ B) (hr : 0 < r) (hr' : r ≤ 1) (hM : 1 ≤ M₁)
    (hG : G + Real.log N ≤ Hf) (he : (e:ℝ)*Real.log p ≤ Hf) (hX : 0 ≤ X) (ha : X ≤ Ha)
    (hrow : ∀ (w : ↥(receivingPlaces F place)) i, good w.val i →
      ∀ (hx : chartKeep C Q label (src i)) j t,
      ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
        (sectionValue C.U (C.coord t) (gridBlock Q label (src i) j).toMul.left
          (hx j))‖ ≤ (p : ℝ)^e)
    (hz : ∀ v ∉ receivingPlaces F place, ∀ i, good v i →
      ∀ (h : chartKeep C Q label (src i)) j t,
        v (sectionValue C.U (C.coord t) (gridBlock Q label (src i) j).toMul.left (h j)) ≤
          Real.exp (g v)) :
    let k := Fintype.card (Unit ⊕ (Option (Fin n) × ρ))
    let aa := fun _ : InfinitePlace F =>
      (letterArchCost d J bits n k m₀ B δ r M₁ + ((d:ℝ)+J*m₀)*X)/Real.log 2
    ∃ b : FinitePlace F → ℝ, (∀ v, 0 ≤ b v) ∧
      (∀ q, coefficientCost q b aa ≤
        2 * letterCost bits d a b₀ J n k m₀ B δ r M₁ Hf Ha / Real.log 2) ∧
      ∀ (v : FinitePlace F) (u : Option S) i, good v i → ∀ k r,
        v (Option.elim u 1 raw (k,Multiplicative.ofAdd i) (r,Multiplicative.ofAdd i)) ≤ (2 : ℝ)^b v := by
  intro k aa
  let bad := fun v => Finset.univ.filter fun i => ¬ good v i
  have ok (v i) : i ∉ bad v ↔ good v i := by simp [bad]
  have haa : coefficientCost ∅ (fun _ => 0) aa =
      (letterArchCost d J bits n k m₀ B δ r M₁ + ((d:ℝ)+J*m₀)*X)/Real.log 2 := by
    have hdeg : (finrank ℚ F : ℝ) ≠ 0 := by
      exact_mod_cast (show 0 < finrank ℚ F from Module.finrank_pos).ne'
    rw [coefficientCost, Finset.sum_empty, zero_add, ← Finset.sum_mul,
      ← Finset.sum_div, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, div_self hdeg, one_mul]
  obtain ⟨w,hw,hc',hvw,ht⟩ := letterGoodFiniteRatio N g G hg hc
  let idx := fun x : I × D => (x.2,Multiplicative.ofAdd x.1)
  obtain ⟨b,hb₁,hcost,hfin⟩ := letterFiniteBudget C Q label p place hn
    (fun u => (raw u).submatrix idx idx) bad src den hden hb clear w _ hw hc' aa m₀ k B δ r M₁ Hf Ha X
    hB hr hr' hM hG he hX ha haa (fun v i hi => hrow v i ((ok _ _).mp hi))
    (fun v _ i _ _ => ht v _)
    (fun v hv i hi h j t => (hz v hv i ((ok _ _).mp hi) h j t).trans (Real.exp_le_exp.mpr (hvw v)))
  refine ⟨b,hb₁,hcost,?_⟩
  rintro v (_|u) i hi j t
  · change v ((1 : Matrix (D × Multiplicative I) _ F) _ _) ≤ _
    rw [Matrix.one_apply]
    have h1 := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (hb₁ v)
    split
    · rw [map_one]; exact h1
    · rw [map_zero]; exact zero_le_one.trans h1
  · exact hfin v u i ((ok _ _).mpr hi) j t

end Q484.JointCrystal
