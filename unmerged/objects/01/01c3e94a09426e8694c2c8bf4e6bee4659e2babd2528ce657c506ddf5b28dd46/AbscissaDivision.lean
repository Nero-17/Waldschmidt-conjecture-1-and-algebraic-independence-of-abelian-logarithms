import Q484.HeightFull.AbscissaSingle
import Q484.HeightFull.AbscissaCanonical
import Q484.HeightFull.AbscissaEnvelope

namespace Q484.HeightFull
open NumberField Q484.Local Q484.AddChange Q484.Height Q484.Height.MarkedProjection
open scoped Classical
variable {I B F : Type} [AddCommGroup B] [Field F] [NumberField F]
    {K : I → Type} [Fintype I] [∀ i, Fintype (K i)]

theorem markedAbscissasDivision
    (H : B → ℝ) (nonneg : ∀ x, 0 ≤ H x)
    (scale : ∀ (n : ℕ) x, H (n • x) = (n : ℝ)^2 * H x)
    (parallelogram : ∀ x y, H (x+y) + H (x-y) = 2*H x + 2*H y)
    (R P : I → B) (D : ∀ i, K i → B) {N j : ℕ} (hN : 0 < N) (hj : j ≤ N)
    (rel : ∀ i, N • P i = j • R i)
    (a : Values (F:=F) K) (xp xm : ∀ i, K i → F)
    (C : ℝ)
    (hw : ∀ i, affineHeight (fun _ : Unit => a.W i) ≤ 2 * H (P i) + C)
    (hp : ∀ i k, affineHeight (fun _ : Unit => xp i k) ≤ 2 * H (P i + D i k) + C)
    (hm : ∀ i k, affineHeight (fun _ : Unit => xm i k) ≤ 2 * H (P i - D i k) + C) :
    jointEnvelope (markedAbscissas a xp xm)
      (((Fintype.card I : ℝ) + 2 * Fintype.card (Σ i, K i)) *
        (4 * (∑ i, H (R i)) + 4 * (∑ z : Σ i, K i, H (D z.1 z.2)) + C)) := by
  classical
  have hr (i : I) : H (R i) ≤ ∑ l, H (R l) :=
    Finset.single_le_sum (f := fun l => H (R l)) (fun _ _ => nonneg _) (Finset.mem_univ i)
  have hd (i : I) (k : K i) : H (D i k) ≤ ∑ z : Σ i, K i, H (D z.1 z.2) :=
    Finset.single_le_sum (f := fun z : Σ i, K i => H (D z.1 z.2))
      (fun _ _ => nonneg _) (Finset.mem_univ ⟨i,k⟩)
  apply markedAbscissasEnvelope a xp xm
  · intro i
    apply abscissaSingle
    have h := (abscissaCanonical H nonneg scale parallelogram (0:B) hN hj (rel i)).1
    have h0 : 0 ≤ ∑ z : Σ i, K i, H (D z.1 z.2) := Finset.sum_nonneg fun _ _ => nonneg _
    linarith only [hw i, h, hr i, nonneg (R i), h0]
  · intro i k
    apply abscissaSingle
    have h := (abscissaCanonical H nonneg scale parallelogram (D i k) hN hj (rel i)).2.1
    linarith only [hp i k, h, hr i, hd i k]
  · intro i k
    apply abscissaSingle
    have h := (abscissaCanonical H nonneg scale parallelogram (D i k) hN hj (rel i)).2.2
    linarith only [hm i k, h, hr i, hd i k]

#print axioms markedAbscissasDivision
end Q484.HeightFull
