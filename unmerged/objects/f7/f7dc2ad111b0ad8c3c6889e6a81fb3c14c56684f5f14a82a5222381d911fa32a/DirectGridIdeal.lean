import Q484.HeightFull.ChosenIdealWord
import Q484.SignedFull.DirectGridPolynomial

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.MovingCompare Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
open Q484.Smooth Q484.Spectral NumberField
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {I J X Y W V S F : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
    {D : Ideal (𝓞 F)} {m s len n r : ℕ}

theorem sampledOpsIdeal
    (letters : S → Matrix X X (MvPolynomial (MarkParam I J) F))
    (digits : Fin (m*s) × Bool → ℤ → List S)
    (u : Fin (m*s) × Bool → ℕ → ℤ) (w : Fin (m*s) × Bool → ℕ → F)
    (c : Fin (m*s) × Bool → Matrix X X F) (T : Finset ℕ)
    (hop : ∀ z i j, gridIdealClear D (letters z i j))
    (hl : ∀ t z, (digits t z).length ≤ len)
    (hw : ∀ t j, j ∈ T → IdealClears D (w t j))
    (hc : ∀ t i j, IdealClears D (c t i j)) :
    let base := entryBasis (Ξ := S) (X := X) (F := F)
    let coef := fun q (j : X × X) => letters q j.1 j.2
    let op := sampledOps (weightedLetters base coef Finset.univ) digits u
    let poly : Fin (m*s) × Bool → Matrix X X (MvPolynomial (MarkParam I J) F) := fun t => (∑ j ∈ T, (C (w t j) : MvPolynomial (MarkParam I J) F) • op t j) + (c t).map C
    ∀ t i j, gridIdealClear (D^(len+1)) (poly t i j) := by
  intro base coef op poly t i j
  have he : weightedLetters base coef Finset.univ = letters := weighted_entries letters
  unfold poly op
  rw [he, pow_succ']
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  have hs : gridIdealClear (D * D^len) (∑ a ∈ T, (C (w t a) : MvPolynomial (MarkParam I J) F) *
      sampledOps letters digits u t a i j) := by
    refine gridIdealClear.sum _ _ _ ?_
    intro a ha
    exact (gridIdealClear.of_scalar (hw t a ha)).mul
      (gridIdealClear.wordBound hop (digits t (u t a)) (hl t _) i j)
  exact hs.add (gridIdealClear.of_scalar ((hc t i j).restrict Ideal.mul_le_right))

theorem gridPolynomialIdeal (places : Finset V)
    (letters : ↥places → S → Matrix X X (MvPolynomial (MarkParam I J) F))
    (digits : Fin (m*s) × Bool → ℤ → List S)
    (u : Fin (m*s) × Bool → ℕ → ℤ) (w : Fin (m*s) × Bool → ℕ → F)
    (c : Fin (m*s) × Bool → Matrix X X F) (T : Finset ℕ)
    (z : F) (words : W → List (Fin (m*s) × Bool))
    (out : Word I J r → Matrix Y X F) (input : Matrix X Y F)
    (hop : ∀ v a i j, gridIdealClear D (letters v a i j))
    (hl : ∀ t a, (digits t a).length ≤ len)
    (hw : ∀ t j, j ∈ T → IdealClears D (w t j))
    (hc : ∀ t i j, IdealClears D (c t i j))
    (hz : IdealClears D z) (hn : ∀ a, (words a).length ≤ n)
    (ho : ∀ b i j, IdealClears D (out b i j)) (hi : ∀ i j, IdealClears D (input i j)) :
    let base := entryBasis (Ξ := S) (X := X) (F := F)
    let coef := fun v q (j : X × X) => letters v q j.1 j.2
    let op := fun v => sampledOps (weightedLetters base (coef v) Finset.univ) digits u
    let poly : ↥places → Fin (m*s) × Bool → Matrix X X (MvPolynomial (MarkParam I J) F) := fun v t => (∑ j ∈ T, (C (w t j) : MvPolynomial (MarkParam I J) F) • op v t j) + (c t).map C
    ∀ v l k b, gridIdealClear (D^(3+(len+1)*n)) (gridPolynomial places poly z words out input v l k b) := by
  intro base coef op poly v l k b
  unfold gridPolynomial
  split
  · rename_i hv
    have he : D^(3+(len+1)*n) = D * (D * ((D^(len+1))^n * D)) := by
      rw [pow_add, pow_mul, pow_succ, pow_two]
      ac_rfl
    rw [he]
    have hp : ∀ t i j, gridIdealClear (D^(len+1)) (poly ⟨v,hv⟩ t i j) :=
      sampledOpsIdeal _ digits u w c T (hop ⟨v,hv⟩) hl hw hc
    exact gridIdealClear.slice hp (ho b) hi hz hn l k
  · exact gridIdealClear.zero _

#print axioms sampledOpsIdeal
#print axioms gridPolynomialIdeal
end Q484.Signed.Direct

