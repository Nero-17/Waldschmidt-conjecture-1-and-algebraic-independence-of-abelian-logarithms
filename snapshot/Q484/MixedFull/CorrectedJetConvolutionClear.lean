import Q484.MixedFull.CorrectedTorusClear
import Q484.MixedFull.MixedGridPolynomial
import Q484.MixedFull.CenterCharacter
import Q484.MixedFull.ProductJet
import Q484.HeightGrid.MarkProductIntegral
import Q484.HeightGrid.SeriesDenom

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.ReceivingFull Q484.Readout Q484.Geometry Q484.Local Q484.Smooth
open Q484.Criterion Q484.PositiveSection Q484.Spread Q484.Division MvPolynomial
open NumberField Q484.HeightGrid Q484.Arch
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F]

theorem jetConvolution_clearsGrid {V : Type} {l J a b : ℕ}
    {P Q : (Fin l → ℕ) → MvPolynomial V F}
    (hP : ∀ k, (∑ i, k i) ≤ J → clearsGrid a (P k))
    (hQ : ∀ k, (∑ i, k i) ≤ J → clearsGrid b (Q k))
    (k : Fin l → ℕ) (hk : (∑ i, k i) ≤ J) :
    clearsGrid (a*b) (jetConvolution P Q k) := by
  unfold jetConvolution
  refine clearsGrid.sum _ _ _ ?_
  intro i hi
  exact (hP (k-i) ((Finset.sum_le_sum (fun t _ => Nat.sub_le (k t) (i t))).trans hk)).mul
    (hQ i ((Finset.sum_le_sum (fun t _ => (Finset.mem_Iic.mp hi) t)).trans hk))

theorem productJet_clearsGrid {V G : Type} [DecidableEq G] {l J a : ℕ}
    (P : G → (Fin l → ℕ) → MvPolynomial V F)
    (hP : ∀ y k, (∑ i, k i) ≤ J → clearsGrid a (P y k))
    (i j : JetIndex l J × G) : clearsGrid a (productJet J P i j) := by
  simp only [productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
  split
  · apply hP
    refine (Finset.sum_le_sum (fun t _ => Nat.sub_le (i.1.val t) (j.1.val t))).trans ?_
    exact (Nat.le_succ _).trans i.1.property
  · exact ⟨0,by simp⟩

theorem correctedGridPoly_clearsGrid {n dim l N : ℕ} [NeZero N] {T : Type} [Fintype T]
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    {K : Type} [Field K] [Algebra K F]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}
    (chart : RegularChart E.total base ρ)
    (D : Fin n → Γ(E.total.left,chart.U) → Γ(E.total.left,chart.U))
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (y : FullGrid (Fin n ⊕ T) N) (A J : ℕ)
    (q : MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (χ : T → ℤ) (t : Fin l) (weights : Fin l → ℤ) {a : ℕ}
    (hp : ∀ k, (∑ i, k i) ≤ J → clearsGrid a (mixedGridPolynomial e h chart D label y A J q k))
    (k : Fin l → ℕ) (hk : (∑ i, k i) ≤ J) :
    clearsGrid (a * (N ^ A * A.factorial * J.factorial * J.factorial))
      (jetConvolution
        (fun b : Fin l → ℕ => mixedGridPolynomial e h chart D label y A (max J (∑ s, b s)) q b)
        (correctedTorusJet (Fin n) y.1.val N (label y.2.1).2.toMul χ t
          (markedWeight (Fin n) χ t (fun i => (weights i : F))) A) k) := by
  refine jetConvolution_clearsGrid ?_ ?_ k hk
  · intro b hb
    rw [max_eq_left hb]
    exact hp b hb
  · exact correctedTorusJet_clearsGrid y.1.val A (NeZero.ne N) _ (labelCharacterRoot label y.2.1)
      χ t weights

#print axioms jetConvolution_clearsGrid
#print axioms productJet_clearsGrid
#print axioms correctedGridPoly_clearsGrid
end Q484.Mixed
