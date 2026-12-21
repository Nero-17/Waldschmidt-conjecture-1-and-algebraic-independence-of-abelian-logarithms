import JZTowerSegment
import JZTowerRank

namespace Q484.Local
open NumberField IsDedekindDomain MvPolynomial
open scoped NumberField

theorem towerUniformFactorialBound {F W : Type} [Field F]
    (K : W → Type) [∀ w, NormedField (K w)] [∀ w, Algebra F (K w)]
    (hNat : ∀ w (n : ℕ), 0 < n → ‖(n : K w)‖⁻¹ ≤ (n : ℝ))
    (T B c : ℕ) (w : W) :
    ‖algebraMap F (K w) ((T.factorial : F)^c * (2 : F)^B)‖⁻¹ ≤
      (T.factorial : ℝ)^c * (2 : ℝ)^B := by
  have h := hNat w (T.factorial^c * 2^B)
    (Nat.mul_pos (pow_pos (Nat.factorial_pos T) _) (pow_pos (by decide) _))
  simpa only [map_mul, map_pow, map_natCast, map_ofNat, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat] using h

theorem towerBlockCommonFactorial (ρ : ℝ) (hρ : 8 ≤ ρ) (N : ℕ)
    (enough : ⌈ρ^60⌉₊ ≤ N) (B c : ℕ) (g : Fin (N / ⌈ρ^60⌉₊)) :
    (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g).factorial^c * 2^B ∣
      (2 * ⌈ρ^60⌉₊).factorial^c * 2^B := by
  have ht := (Q484.HeightGrid.towerGridSegmentBudget ρ hρ N enough g).2.1
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial ht) c)
    (dvd_refl _)

set_option maxHeartbeats 1800000 in
theorem groupedTowerFactorialCorrection60 {F W I D V S : Type} [Field F] [NumberField F]
    (ρ : ℝ) (hρ : 8 ≤ ρ) (N : ℕ) [DecidableEq D] [Fintype D] [Fintype I] [DecidableEq I]
    (fw : fullBallApproximation F)
    (K : W → Type) [∀ w, NormedField (K w)] [∀ w, Algebra F (K w)]
    (prime : W → HeightOneSpectrum (𝓞 F))
    (compat : ∀ w (x : F), ‖algebraMap F (K w) x‖ ≤ 1 → (prime w).valuation F x ≤ 1)
    (ultra : ∀ w (x y : K w), ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (B c : ℕ) (enough : ⌈ρ^60⌉₊ ≤ N)
    (r : (Fin (N / ⌈ρ^60⌉₊)) → Finset (FinitePlace F))
    (bad : ∀ g, FinitePlace F → Finset (Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g)))
    (bad' : ∀ g, InfinitePlace F → Finset (Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g)))
    (Mf : (Fin (N / ⌈ρ^60⌉₊)) → FinitePlace F → ℝ) (Ma : (Fin (N / ⌈ρ^60⌉₊)) → InfinitePlace F → ℝ)
    (f : ∀ g, Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) → FinitePlace F → ℝ) (a : ∀ g, Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) → InfinitePlace F → ℝ)
    (H : ℝ) (hh : 0 ≤ H)
    (hc : ∀ g l, (bad g l).card ≤ c)
    (hs : ∀ g l, l ∉ r g → bad g l = ∅)
    (htwo : ∀ g (l : FinitePlace F), l ∉ r g → l ((2 : F)^B) = 1)
    (hone : ∀ g l, l ∉ r g → Mf g l = 1)
    (hval : ∀ g (l : FinitePlace F), l ∈ r g → ∃ x : F, x ≠ 0 ∧ l x = Mf g l)
    (hm : ∀ g l, 1 ≤ Mf g l) (hm' : ∀ g l, 0 < Ma g l)
    (hf : ∀ g l, l ∈ r g → Real.log (Mf g l) ≤ ∑ i, f g i l)
    (ha : ∀ g l, Real.log (Ma g l) ≤ ∑ i, a g i l)
    (hrow : ∀ g i, coefficientCost (r g) (f g i) (a g i) ≤ H)
    (hb : ballThreshold F + ((2 * ⌈ρ^60⌉₊ : ℕ) : ℝ) * H ≤ B * Real.log 2)
    (hNat : ∀ w (n : ℕ), 0 < n → ‖(n : K w)‖⁻¹ ≤ (n : ℝ))
    (idx : I ≃ Σ g, Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) × D)
    (raw : S → ∀ g, Matrix (Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) × D) (Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) × D) (MvPolynomial V F))
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (X Y : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hcinf : ∀ g l, (bad' g l).card ≤ c)
    (hu : ∀ g i h, ‖rowVandermonde (rowNode (s := Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) ℂ) c i h‖ ≤ X)
    (hl : ∀ g l h j, ‖rowLagrange (rowNode ℂ) (bad' g l) c h j‖ ≤ Y)
    (block : ∀ g u (i j : Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    (full : ∀ g (l : FinitePlace F) u d i k r, l ((raw u g (i,k) (i,r)).coeff d) ≤ Mf g l)
    (reg : ∀ g (l : FinitePlace F) u d i, i ∉ bad g l → ∀ k r,
      l ((raw u g (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ b l)
    (full' : ∀ g (l : InfinitePlace F) u d i k r,
      ‖l.embedding ((raw u g (i,k) (i,r)).coeff d)‖ ≤ Ma g l)
    (reg' : ∀ g (l : InfinitePlace F) u d i, i ∉ bad' g l → ∀ k r,
      ‖l.embedding ((raw u g (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ aa l) :
    ∃ U : Matrix I I F, ((1 - U).rank : ℝ) * ρ^60 ≤ (Fintype.card I : ℝ) * (c : ℝ) ∧ (1 - U).rank ≤ (∑ _g : (Fin (N / ⌈ρ^60⌉₊)), c * Fintype.card D) ∧
      (∀ w i j, ‖algebraMap F (K w) (U i j)‖ ≤ max 1 (((2 * ⌈ρ^60⌉₊).factorial : ℝ)^c * (2 : ℝ)^B)) ∧
      (∀ (l : FinitePlace F) (u : S) i j (d : V →₀ ℕ),
        l (((sumGrid idx (raw u)).map (fun q => q.coeff d) * U) i j) ≤
          max (l ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b l * (l (((2 * ⌈ρ^60⌉₊).factorial : F) ^ c))⁻¹)) ∧
      (∀ (l : InfinitePlace F) (u : S) i j (d : V →₀ ℕ),
        ‖l.embedding (((sumGrid idx (raw u)).map (fun q => q.coeff d) * U) i j)‖ ≤
          (2 : ℝ) ^ aa l + c * (X * ((2 : ℝ) ^ aa l * Y + 1))) := by
  exact groupedTowerCorrection60 ρ hρ N fw K prime compat ultra
    (2 * ⌈ρ^60⌉₊) B c (fun g =>
      (Q484.HeightGrid.towerGridSegmentBudget ρ hρ N enough g).2.1)
    r bad bad' Mf Ma f a H (((2 * ⌈ρ^60⌉₊).factorial : ℝ)^c * (2 : ℝ)^B)
    hh hc hs htwo hone hval hm hm' hf ha hrow hb
    (towerUniformFactorialBound (F := F) K hNat _ B c)
    (by positivity) idx raw b aa X Y hx hy hcinf hu hl block full reg full' reg'

end Q484.Local
