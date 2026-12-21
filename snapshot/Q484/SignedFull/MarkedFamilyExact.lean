import Q484.SignedFull.RightSlice
import Q484.SignedFull.MarkedFamilyTransfer
import Q484.SignedFull.RegisterSample
namespace Q484.Signed
open Q484.HeightGrid Q484.Upper Q484.Quant Q484.MovingCompare
open Q484.General
open Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix MvPolynomial
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s H N : ℕ}
    {X : Type} [Fintype X] [DecidableEq X] {Ξ W : Type}
    {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {x : ℝ}
    {Z : Ξ → Matrix X X K} {digits : Fin (m*s) × Bool → ℤ → List Ξ}

open Q484.Height Q484.Crystal Q484.Readout
variable {D : Type}
theorem cm_exact_sample_register {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ) (a : MarkIndex I J → ℤ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (n : ℂ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (hτ : U.det ≠ 0)
    {L : ℕ} (i : MarkParam I J → Fin L) (y : MarkPower I J r)
    (base : Ξ → D → Matrix X X K) (coef : Ξ → D → MvPolynomial (MarkParam I J) K)
    (S : Finset D) (scale : K)
    (out : Word I J r → Matrix (sliceEndpoint H m N s) X K)
    (input : Matrix X (sliceEndpoint H m N s) K)
    (w : Fin (m*s) × Bool → ℕ → K) (c : Fin (m*s) × Bool → Matrix X X K)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)
    :
    let node := fun j => gridNode K (i j)
    let op := sampledOps (weightedLetters base coef S) digits u
    let poly := fun t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial (MarkParam I J) K) • op t j) + (c t).map C
    let P := fun l k b => C scale * Q484.Tensor.sliceMatrix poly word ((out b).map C) (input.map C) l k
    ∀ (v : OrbitLetters τ g x (sampledLetters base coef S node) digits)
    (fee rank digits₀ : ℕ)
    (hrank : ∀ t z, ((digits t z).map fun l => (v.error l).rank).sum ≤ fee ∧
      (if (digits t z).isEmpty then Fintype.card ((v.H × v.A) × v.I) - Fintype.card X else 0) +
        ((digits t z).map v.cost).sum ≤ fee)
    (hc : ∀ t, ((c t).map (orbitEmbedding τ g)).rank ≤ rank)
    (R δ coreBound cap entryBound budget tolerance : ℝ)
    (hU : 0 ≤ v.U) (hV : 0 ≤ v.V) (hR : 0 ≤ R) (hd : 0 ≤ δ) (hb : 0 ≤ coreBound)
    (he : ∀ t, (∑ j ∈ waveIndices x, ‖orbitEmbedding τ g (w t j)‖ *
      ((Fintype.card X : ℝ)^(digits t (u t j)).length *
        ((digits t (u t j)).length + 1 : ℕ) * v.digitSize^(digits t (u t j)).length * v.digitError)) ≤ δ)
    (ha : ∀ t i j, ‖(((∑ l ∈ waveIndices x, (C (w t l) : MvPolynomial (MarkParam I J) K) • op t l) +
      (c t).map C).map (eval node)).map (orbitEmbedding τ g) i j‖ + δ ≤ R)
    (ho : ∀ l j, ‖wordEndpoint row col r a U n hn Ω hτ i (fun b => orbitEmbedding τ g scale • (out b).map (orbitEmbedding τ g)) y l j‖ ≤ R)
    (hi : ∀ i j, ‖input.map (orbitEmbedding τ g) i j‖ ≤ R)
    (hcore : ∀ t, (∑ j ∈ waveIndices x, ‖orbitEmbedding τ g (w t j)‖ *
      ((Fintype.card v.H : ℝ) * v.matrixSize)^(digits t (u t j)).length) ≤ coreBound)
    (hbudget : (Fintype.card X : ℝ)^2 * v.U * R * v.V + coreBound ≤ budget)
    (hleft : (Fintype.card X : ℝ) * (v.U * R) ≤ cap)
    (hright : (Fintype.card X : ℝ) * (R * v.V) ≤ cap)
    (hcap : coreBound ≤ cap)
    (hentry : cap + 2 / (2 : ℝ)^digits₀ ≤ entryBound) (hdigits : cap ≤ 2^digits₀)
    (htol : (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * δ ≤ tolerance),
    ∀ {V : Type} (n₀ : ℕ) (idx : V → Option (MarkIndex I J))
      (ops : Fin (m*s) × Bool → Matrix X X (MvPolynomial V K)),
      (∀ z, (ops z).map (chartSubstitution row col n₀ idx) = poly z) →
    let shift := fun l k => (C scale : MvPolynomial V K) * Q484.Tensor.sliceMatrix ops word
      ((directionEndpoint r out).map C) (input.map C) l k
    RegisterModel v.H v.I H m N s (Fintype.card v.A) digits₀
      (rank + (waveIndices x).card * (fee + fee)) entryBound budget tolerance
      (Matrix.of fun l k => correctedSite row col r a (orbitEmbedding τ g) U n hn Ω hτ i
        (chartWords r id (chartSubstitution row col n₀ idx (shift l k)) (P l k)) y) := by
  intro node op poly P v fee rank digits₀ hrank hc R δ coreBound cap entryBound budget tolerance
    hU hV hR hd hb he ha ho hi hcore hbudget hleft hright hcap hentry hdigits htol
    V n₀ idx ops eq shift
  have same (l k) : chartWords r id (chartSubstitution row col n₀ idx (shift l k)) (P l k) = P l k := by
    have h := right_slice_words r row col n₀ idx ops word out input scale l k
    rw [show (fun z => (ops z).map (chartSubstitution row col n₀ idx)) = poly from funext eq] at h
    exact h
  simp only [same]
  exact signed_sample_register (digits := digits) (τ := τ) (g := g) (x := x)
    row col r a U n hn Ω hτ i y base coef S scale out input w c u hu
    v fee rank digits₀ hrank hc R δ coreBound cap entryBound budget tolerance
    hU hV hR hd hb he ha ho hi hcore hbudget hleft hright hcap hentry hdigits htol
end
end Q484.Signed
