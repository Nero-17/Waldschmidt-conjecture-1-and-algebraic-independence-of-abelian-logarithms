import Q484.SignedFull.DirectRightSample
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.MovingCompare Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
open Q484.Smooth Q484.Spectral
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem sampled_ops_pair {I J X F S K : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Fintype X] [DecidableEq X] [NormedField K] [IsUltrametricDist K]
    (σ : F →+* K) (x : MarkParam I J → K)
    (letters : S → Matrix X X (MvPolynomial (MarkParam I J) F)) (raw : S → Matrix X X F)
    {m s : ℕ} (digits : Fin (m*s) × Bool → ℤ → List S)
    (u : Fin (m*s) × Bool → ℕ → ℤ) (w : Fin (m*s) × Bool → ℕ → F)
    (c : Fin (m*s) × Bool → Matrix X X F) (T : Finset ℕ)
    {p : ℕ} {B D δ : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ δ)
    (hw : ∀ t j, j ∈ T → ‖σ (w t j)‖ ≤ B)
    (hc : ∀ t i j, ‖σ (c t i j)‖ ≤ B * D^(p+1))
    (hD : 1 ≤ D) (hl : ∀ t z, (digits t z).length ≤ p)
    (hop : ∀ z i j, localPair D δ (σ (raw z i j)) (eval x (MvPolynomial.map σ (letters z i j)))) :
    let base := entryBasis (Ξ := S) (X := X) (F := F)
    let coef := fun q (j : X × X) => letters q j.1 j.2
    let op := sampledOps (weightedLetters base coef Finset.univ) digits u
    let poly := fun t => (∑ j ∈ T, (C (w t j) : MvPolynomial (MarkParam I J) F) • op t j) + (c t).map C
    let ops := fun t => (∑ j ∈ T, w t j • ((digits t (u t j)).map raw).prod) + c t
    ∀ t i j, localPair (B*D^(p+1)) (B*(δ*D^p)) (σ (ops t i j))
      ((poly t).map ((eval x).comp (MvPolynomial.map σ)) i j) := by
  intro base coef op poly ops t i j
  have he : weightedLetters base coef Finset.univ = letters := weighted_entries letters
  have ultra : ∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖ := fun _ _ => IsUltrametricDist.norm_add_le_max _ _
  refine right_letter_receive σ ultra x op (fun t j => ((digits t (u t j)).map raw).prod)
    w c T hB (mul_nonneg hd (pow_nonneg (zero_le_one.trans hD) _)) hw hc ?_ t i j
  intro a b _ l k
  unfold op
  rw [he]
  exact right_digit_receive σ ultra x letters raw (digits a (u a b)) hD hd (hl _ _)
    (fun z _ => hop z) l k

#print axioms sampled_ops_pair
end Q484.Signed.Direct
