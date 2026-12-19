import Q484.SignedFull.PricedSignedSite
import Q484.SignedFull.RightLiftSample
namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
open Q484.Smooth Q484.Spectral Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {I J V X F W Y : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)
    (row col : J → I) (scale : ℕ) (idx : V → Option (MarkIndex I J))
    {m s : ℕ} {Ξ : Type}

theorem original_slice_sum {K Z : Type} [Field K] [CharZero K] (σ : F →+* K)
    (M : Z → Matrix X X F) (words : W → List Z) (out : Word I J r → Matrix Y X F)
    (input : Matrix X Y F) (α : F) (l : W × Y) (k : Y) :
    σ (α * sliceMatrix M words (directionEndpoint r out) input l k) =
    ∑ b, σ (α * sliceMatrix M words (out b) input l k) *
      pureCoordinates (2*r) (direction I J K) b := by
  have hd (j : Col I J) : σ (direction I J F j) = direction I J K j := by
    cases j <;> simp [direction, rawFrame, Matrix.one_apply, apply_ite σ]
  simp only [sliceMatrix,Matrix.of_apply,directionEndpoint,Matrix.sum_mul,Matrix.smul_mul,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [map_mul,pureCoordinates,map_prod,hd]
  ring

theorem right_lift_per_word {K : Type} [NormedField K] [CharZero K] (σ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : MarkParam I J → K) (letters : Ξ → Matrix X X (MvPolynomial V F))
    (corr : Matrix X X F) (lift : Ξ → Matrix X X F) (Dstar : Ξ → Matrix X X K)
    (actual : Ξ → Matrix X X F) (digits : Fin (m*s) × Bool → ℤ → List Ξ)
    (u : Fin (m*s) × Bool → ℕ → ℤ) (w : Fin (m*s) × Bool → ℕ → F)
    (c : Fin (m*s) × Bool → Matrix X X F) (S : Finset ℕ)
    {p : ℕ} {B D δ ε : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ δ)
    (hw : ∀ t j, j ∈ S → ‖σ (w t j)‖ ≤ B)
    (hc : ∀ t i j, ‖σ (c t i j)‖ ≤ B * D^(p+1))
    (hD : 1 ≤ D) (hl : ∀ t z, (digits t z).length ≤ p)
    (hdD : δ ≤ D) (heD : ε ≤ D) (hL : ∀ z i j, ‖σ (actual z i j)‖ ≤ D)
    (words : W → List (Fin (m*s) × Bool)) (out : Word I J r → Matrix Y X F) (input : Matrix X Y F) (α : F)
    {R : ℝ} {n : ℕ} (hBD : 1 ≤ B*D^(p+1)) (hα : ‖σ α‖ ≤ R)
    (hlen : ∀ w, (words w).length ≤ n)
    (ho : ∀ b i j, ‖σ (out b i j)‖ ≤ B*D^(p+1))
    (hi : ∀ i j, ‖σ (input i j)‖ ≤ B*D^(p+1))
    (l : W × Y) (k : Y) :
    let Dp := fun z => (letters z).map (fun p => eval x (MvPolynomial.map σ (chartSubstitution row col scale idx p)))
    let E := fun z => (actual z).map σ - Dstar z + Dp z * (1 - corr.map σ)
    (∀ z i j, ‖Dstar z i j - Dp z i j‖ ≤ δ) →
    (∀ z i j, ‖E z i j - σ (lift z i j)‖ ≤ ε) →
    let raw : Ξ → Matrix X X (MvPolynomial V F) := fun z =>
      letters z * corr.map (C : F →+* MvPolynomial V F) + (lift z).map C
    let base := entryBasis (Ξ := Ξ) (X := X) (F := F)
    let coeff := fun a (b : X × X) => raw a b.1 b.2
    let coef := fun a b => chartSubstitution row col scale idx (coeff a b)
    let rawOp := sampledOps (weightedLetters base coeff Finset.univ) digits u
    let op := sampledOps (weightedLetters base coef Finset.univ) digits u
    let poly := fun t => (∑ j ∈ S, (C (w t j) : MvPolynomial V F) • rawOp t j) + (c t).map C
    let model := fun t => (∑ j ∈ S, (C (w t j) : MvPolynomial (MarkParam I J) F) • op t j) + (c t).map C
    let M := fun t => (∑ j ∈ S, w t j • ((digits t (u t j)).map actual).prod) + c t
    let shift := C α * sliceMatrix poly words ((directionEndpoint r out).map C) (input.map C) l k
    let T := fun b => C α * sliceMatrix model words ((out b).map C) (input.map C) l k
    let original := fun b => σ (α * sliceMatrix M words (out b) input l k)
    σ (α * sliceMatrix M words (directionEndpoint r out) input l k) =
      ∑ b, original b * pureCoordinates (2*r) (direction I J K) b ∧
    ∀ b, localPair (R*(B*D^(p+1))^(n+2)) (R*((B*(max δ ε*D^p))*(B*D^(p+1))^(n+1)))
      (original b) (eval x (MvPolynomial.map σ (T b))) := by
  intro Dp E hDstar hLift raw base coeff coef rawOp op poly model M shift T original
  refine ⟨original_slice_sum r σ M words out input α l k,?_⟩
  intro b
  have heq : model = fun t => (poly t).map (chartSubstitution row col scale idx) :=
    funext fun t => (chart_sampled_poly row col scale idx base coeff Finset.univ digits u w c S t).symm
  have hraw : weightedLetters base coeff Finset.univ = raw := weighted_entries raw
  have hop := right_lift_site row col scale idx σ ultra x letters actual Dstar corr lift hdD heD hL hDstar hLift
  have hδ : 0 ≤ max δ ε := hd.trans (le_max_left _ _)
  have hdigit := fun (t : Fin (m*s) × Bool) (a : ℕ) (_ : a ∈ S) =>
    right_digit_receive row col scale idx σ ultra x raw actual (digits t (u t a))
      hD hδ (hl t (u t a)) (fun z _ => hop z)
  have hletter := right_letter_receive row col scale idx σ ultra x
    (fun t a => ((digits t (u t a)).map raw).prod)
    (fun t a => ((digits t (u t a)).map actual).prod) w c S hB
    (mul_nonneg hδ (pow_nonneg (zero_le_one.trans hD) p)) hw hc hdigit
  unfold T
  rw [heq, ← chart_slice row col scale idx poly words (out b)]
  refine right_receive row col scale idx σ ultra x poly M words (out b) input α hBD
    (mul_nonneg hB (mul_nonneg hδ (pow_nonneg (zero_le_one.trans hD) p))) hα hlen ?_ (ho b) hi l k
  unfold poly rawOp
  rw [hraw]
  exact hletter

#print axioms original_slice_sum
#print axioms right_lift_per_word
end Q484.HeightGrid
