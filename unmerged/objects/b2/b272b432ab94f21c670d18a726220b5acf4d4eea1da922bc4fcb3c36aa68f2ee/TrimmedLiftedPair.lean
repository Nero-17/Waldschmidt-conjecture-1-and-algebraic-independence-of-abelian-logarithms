import Q484.SignedFull.TrimmedLifted
import Q484.SignedFull.TrimmedLiftedWord
namespace Q484.Signed
open Q484.HeightGrid Q484.Upper Q484.Quant Q484.MovingCompare Q484.General
open Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix MvPolynomial
open Q484.Height Q484.Crystal Q484.Readout Q484.CompareFull Q484.Division
open Q484.Local Q484.Mixed NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option Elab.async false

theorem trimmed_sample_of_pair {F Base S V I₀ J₀ Y W : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F] [IsScalarTower ℚ Base F]
    [Fintype Y] [DecidableEq Y] [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (r : ℕ) (marks : MarkIndex I₀ J₀ → ℤ)
    {length s : ℕ} (H₀ N : ℕ) (radius : ℝ) (digits : Fin (length*s) × Bool → ℤ → List S)
    (K : W → Type) [∀ v, NormedField (K v)] [∀ v, IsUltrametricDist (K v)] (σ : ∀ v, F →+* K v)
    (x : ∀ v, MarkParam I₀ J₀ → K v)
    (op : W → S → Matrix Y Y (MvPolynomial V F)) (raw : S → Matrix Y Y F)
    (U : Matrix Y Y F) (corr : W → Matrix Y Y F) (lift : W → S → Matrix Y Y F)
    (deleted q e : ℕ) (M P : ℝ)
    (hM : 0 ≤ M) (hP : 0 ≤ P)
    (hden : ∀ v u i j, ∃ t : 𝓞 F, ((q^(2*e):ℕ):F) * lift v u i j = algebraMap (𝓞 F) F t)
    (hrank : ∀ v u, (lift v u).rank ≤ deleted + (1 - U).rank + (1 - corr v).rank)
    (pair : ∀ v u i j,
      let repl := op v u * (corr v).map (C : F →+* MvPolynomial V F) + (lift v u).map C
      localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ v ((raw u * U) i j))
        (eval (x v) (MvPolynomial.map (σ v) (chartSubstitution row col scale idx (repl i j))))) :
    TrimmedSample (Base := Base) row col scale idx r marks H₀ N radius digits
      K σ x op raw U corr lift deleted q e M P := by
  unfold TrimmedSample
  intro site letters adj emb point actual rc rl Dp₀ δp τ g U₀ n hn Ω hτ L i y siteLetters ρ cost b₀ steps fit priced
    scalar out input w c u hwu p Bp Rp hBp hwp hcp hlp hBD hα ho hi
    base matrix raw' pairs b coef node op' poly P' rawOp ops shift Mp
  refine ⟨?_,?_,?_⟩
  · intro dop dw dc dout din dα hdop hdw hdc hdo hdi hda den l k
    exact sample_integral row col scale idx letters adj (lift site) digits u w c (waveIndices radius)
      word (directionEndpoint r out) input scalar hdop (hden site) hdw hdc hdo hdi hda hlp
      (n := length*s) (fun t => (word_length t).le) l k
  · intro l k
    rw [max_self]
    exact right_sample_site r row col scale idx emb
      (fun _ _ => IsUltrametricDist.norm_add_le_max _ _) point matrix actual digits u w c
      (waveIndices radius) hBp (show 0 ≤ δp by unfold δp; positivity) hwp hcp
      (Real.one_le_rpow (by norm_num) hM) hlp (pair site) word out input scalar hBD hα
      (n := length*s) (fun t => (word_length t).le) ho hi l k
  · exact cm_priced_sample_register row col r marks U₀ n hn Ω hτ i y scale idx priced letters adj (lift site)
      rc rl le_rfl (hrank site) (fun _ => rfl) scalar out input w c u hwu

#print axioms trimmed_sample_of_pair
end Q484.Signed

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

theorem right_pair_per_word {K : Type} [NormedField K] [CharZero K] (σ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : MarkParam I J → K) (letters : Ξ → Matrix X X (MvPolynomial V F))
    (corr : Matrix X X F) (lift : Ξ → Matrix X X F)
    (actual : Ξ → Matrix X X F) (digits : Fin (m*s) × Bool → ℤ → List Ξ)
    (u : Fin (m*s) × Bool → ℕ → ℤ) (w : Fin (m*s) × Bool → ℕ → F)
    (c : Fin (m*s) × Bool → Matrix X X F) (S : Finset ℕ)
    {p : ℕ} {B D δ : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ δ)
    (hw : ∀ t j, j ∈ S → ‖σ (w t j)‖ ≤ B)
    (hc : ∀ t i j, ‖σ (c t i j)‖ ≤ B * D^(p+1))
    (hD : 1 ≤ D) (hl : ∀ t z, (digits t z).length ≤ p)
    (words : W → List (Fin (m*s) × Bool)) (out : Word I J r → Matrix Y X F) (input : Matrix X Y F) (α : F)
    {R : ℝ} {n : ℕ} (hBD : 1 ≤ B*D^(p+1)) (hα : ‖σ α‖ ≤ R)
    (hlen : ∀ w, (words w).length ≤ n)
    (ho : ∀ b i j, ‖σ (out b i j)‖ ≤ B*D^(p+1))
    (hi : ∀ i j, ‖σ (input i j)‖ ≤ B*D^(p+1))
    (l : W × Y) (k : Y) :
    let raw : Ξ → Matrix X X (MvPolynomial V F) := fun z =>
      letters z * corr.map (C : F →+* MvPolynomial V F) + (lift z).map C
    (∀ z i j, localPair D δ (σ (actual z i j))
      (eval x (MvPolynomial.map σ (chartSubstitution row col scale idx (raw z i j))))) →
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
    ∀ b, localPair (R*(B*D^(p+1))^(n+2)) (R*((B*(δ*D^p))*(B*D^(p+1))^(n+1)))
      (original b) (eval x (MvPolynomial.map σ (T b))) := by
  intro raw hop base coeff coef rawOp op poly model M shift T original
  refine ⟨original_slice_sum r σ M words out input α l k,?_⟩
  intro b
  have heq : model = fun t => (poly t).map (chartSubstitution row col scale idx) :=
    funext fun t => (chart_sampled_poly row col scale idx base coeff Finset.univ digits u w c S t).symm
  have hraw : weightedLetters base coeff Finset.univ = raw := weighted_entries raw
  have hdigit := fun (t : Fin (m*s) × Bool) (a : ℕ) (_ : a ∈ S) =>
    right_digit_receive row col scale idx σ ultra x raw actual (digits t (u t a))
      hD hd (hl t (u t a)) (fun z _ => hop z)
  have hletter := right_letter_receive row col scale idx σ ultra x
    (fun t a => ((digits t (u t a)).map raw).prod)
    (fun t a => ((digits t (u t a)).map actual).prod) w c S hB
    (mul_nonneg hd (pow_nonneg (zero_le_one.trans hD) p)) hw hc hdigit
  unfold T
  rw [heq, ← chart_slice row col scale idx poly words (out b)]
  refine right_receive row col scale idx σ ultra x poly M words (out b) input α hBD
    (mul_nonneg hB (mul_nonneg hd (pow_nonneg (zero_le_one.trans hD) p))) hα hlen ?_ (ho b) hi l k
  unfold poly rawOp
  rw [hraw]
  exact hletter


#print axioms right_pair_per_word
end Q484.HeightGrid

namespace Q484.Signed
open Q484.HeightGrid Q484.Upper Q484.Quant Q484.MovingCompare Q484.General
open Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix MvPolynomial
open Q484.Height Q484.Crystal Q484.Readout Q484.CompareFull Q484.Division
open Q484.Local Q484.Mixed NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option Elab.async false

def TrimmedWordSample {F S V I₀ J₀ Y W : Type} [Field F] [NumberField F]
    [Fintype Y] [DecidableEq Y] [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (r : ℕ)
    {length s : ℕ} (H₀ N : ℕ) (radius : ℝ) (digits : Fin (length*s) × Bool → ℤ → List S)
    (K : W → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)] (σ : ∀ v, F →+* K v)
    (x : ∀ v, MarkParam I₀ J₀ → K v)
    (op : W → S → Matrix Y Y (MvPolynomial V F)) (raw : S → Matrix Y Y F)
    (U : Matrix Y Y F) (corr : W → Matrix Y Y F) (lift : W → S → Matrix Y Y F)
    (M P : ℝ) : Prop :=
      ∀ site : W,
    let letters := op site
    let corr := corr site
    let σ := σ site
    let point := x site
    let actual := fun z => raw z * U
    let Dp₀ := (2:ℝ)^M
    let δp := (2:ℝ)^(-40*P)
    ∀ (scalar : F)
    (out : Word I₀ J₀ r → Matrix (sliceEndpoint H₀ length N s) Y F)
    (input : Matrix Y (sliceEndpoint H₀ length N s) F)
    (w : Fin (length*s) × Bool → ℕ → F) (c : Fin (length*s) × Bool → Matrix Y Y F)
    (u : Fin (length*s) × Bool → ℕ → ℤ)

    {p : ℕ} {Bp Rp : ℝ} (hBp : 0 ≤ Bp)
    (hwp : ∀ t j, j ∈ waveIndices radius → ‖σ (w t j)‖ ≤ Bp)
    (hcp : ∀ t i j, ‖σ (c t i j)‖ ≤ Bp * Dp₀^(p+1))
    (hlp : ∀ t z, (digits t z).length ≤ p)
    (hBD : 1 ≤ Bp*Dp₀^(p+1)) (hα : ‖σ scalar‖ ≤ Rp)
    (ho : ∀ b i j, ‖σ (out b i j)‖ ≤ Bp*Dp₀^(p+1))
    (hi : ∀ i j, ‖σ (input i j)‖ ≤ Bp*Dp₀^(p+1)),
    let base := entryBasis (Ξ := S) (X := Y) (F := F)
    let matrix : S → Matrix Y Y (MvPolynomial V F) := fun q => letters q * corr.map (C : F →+* MvPolynomial V F) + (lift site q).map C
    let raw := fun q (j : Y × Y) => matrix q j.1 j.2
    let pairs : Finset (Y × Y) := Finset.univ
    let coef := fun q j => chartSubstitution row col scale idx (raw q j)
    let node := fun j => gridNode F (i j)
    let op := sampledOps (weightedLetters base coef pairs) digits u
    let poly := fun t => (∑ j ∈ waveIndices radius, (C (w t j) : MvPolynomial (MarkParam I₀ J₀) F) • op t j) + (c t).map C
    let P := fun l k b => C scalar * Q484.Tensor.sliceMatrix poly word ((out b).map C) (input.map C) l k
    let rawOp := sampledOps (weightedLetters base raw pairs) digits u
    let ops := fun t => (∑ j ∈ waveIndices radius, (C (w t j) : MvPolynomial V F) • rawOp t j) + (c t).map C
    let shift := fun l k => (C scalar : MvPolynomial V F) * Q484.Tensor.sliceMatrix ops word
      ((directionEndpoint r out).map C) (input.map C) l k
    let Mp := fun t => (∑ j ∈ waveIndices radius, w t j • ((digits t (u t j)).map actual).prod) + c t
    ∀ l k,
    let original := fun b => σ (scalar * Q484.Tensor.sliceMatrix Mp word (out b) input l k)
    σ (scalar * Q484.Tensor.sliceMatrix Mp word (directionEndpoint r out) input l k) =
      ∑ b, original b * pureCoordinates (2*r) (direction I₀ J₀ (K site)) b ∧
    ∀ b, localPair (Rp*(Bp*Dp₀^(p+1))^(length*s+2))
      (Rp*((Bp*(δp*Dp₀^p))*(Bp*Dp₀^(p+1))^(length*s+1)))
      (original b) (eval point (MvPolynomial.map σ (P l k b)))

theorem trimmed_word_of_pair {F S V I₀ J₀ Y W : Type} [Field F] [NumberField F]
    [Fintype Y] [DecidableEq Y] [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (r : ℕ)
    {length s : ℕ} (H₀ N : ℕ) (radius : ℝ) (digits : Fin (length*s) × Bool → ℤ → List S)
    (K : W → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)] [∀ v, IsUltrametricDist (K v)] (σ : ∀ v, F →+* K v)
    (x : ∀ v, MarkParam I₀ J₀ → K v)
    (op : W → S → Matrix Y Y (MvPolynomial V F)) (raw : S → Matrix Y Y F)
    (U : Matrix Y Y F) (corr : W → Matrix Y Y F) (lift : W → S → Matrix Y Y F)
    (M P : ℝ) (hM : 0 ≤ M)
    (pair : ∀ v u i j,
      let repl := op v u * (corr v).map (C : F →+* MvPolynomial V F) + (lift v u).map C
      localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ v ((raw u * U) i j))
        (eval (x v) (MvPolynomial.map (σ v) (chartSubstitution row col scale idx (repl i j))))) :
    TrimmedWordSample row col scale idx r H₀ N radius digits K σ x op raw U corr lift M P := by
  unfold TrimmedWordSample
  intro site letters adj emb point actual Dp₀ δp scalar out input w c u p Bp Rp hBp hwp hcp hlp hBD hα ho hi
    base matrix raw' pairs coef node op' poly P' rawOp ops shift Mp l k
  exact right_pair_per_word r row col scale idx emb
    (fun _ _ => IsUltrametricDist.norm_add_le_max _ _) point letters adj (lift site) actual digits
    u w c (waveIndices radius) hBp (show 0 ≤ δp by unfold δp; positivity) hwp hcp
    (Real.one_le_rpow (by norm_num) hM) hlp word out input scalar hBD hα
    (n := length*s) (fun t => (word_length t).le) ho hi l k (pair site)

#print axioms trimmed_word_of_pair
end Q484.Signed
