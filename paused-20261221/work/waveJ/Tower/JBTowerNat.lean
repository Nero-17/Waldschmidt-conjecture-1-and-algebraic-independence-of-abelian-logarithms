import JATowerFactorial
import Q484.Division.ReceivePadic

namespace Q484.Local
open NumberField IsDedekindDomain MvPolynomial Q484.Division
open scoped NumberField
set_option synthInstance.maxSize 8192

theorem towerReceiveNatInv {Base : Type} [Field Base] [NumberField Base]
    (F : Type) [Field F] [NumberField F] [Algebra Base F]
    (p : ℕ) [hp : Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (v : ↥(primesOverFinset place (𝓞 F))) (n : ℕ) (hn : 0 < n) :
    ‖(n : receiveField F p place v)‖⁻¹ ≤ (n : ℝ) := by
  rw [← map_natCast (algebraMap ℚ_[p] (receiveField F p place v)) n,
    norm_algebraMap']
  obtain ⟨j,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.out.ne_one
  have hm' : 1 ≤ m := by
    by_contra! h
    exact hm (by rw [show m = 0 by omega]; exact dvd_zero _)
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, Padic.norm_p,
      Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hm),
      mul_one, inv_pow, inv_inv, Nat.cast_mul, Nat.cast_pow]
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hm')

set_option maxHeartbeats 1800000 in
theorem groupedTowerReceiveCorrection60 {F I D V S : Type} [Field F] [NumberField F]
    (ρ : ℝ) (hρ : 8 ≤ ρ) (N : ℕ) [DecidableEq D] [Fintype D] [Fintype I] [DecidableEq I]
    (fw : fullBallApproximation F)
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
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
      (∀ w i j, ‖algebraMap F (receiveField F p place w) (U i j)‖ ≤ max 1 (((2 * ⌈ρ^60⌉₊).factorial : ℝ)^c * (2 : ℝ)^B)) ∧
      (∀ (l : FinitePlace F) (u : S) i j (d : V →₀ ℕ),
        l (((sumGrid idx (raw u)).map (fun q => q.coeff d) * U) i j) ≤
          max (l ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b l * (l (((2 * ⌈ρ^60⌉₊).factorial : F) ^ c))⁻¹)) ∧
      (∀ (l : InfinitePlace F) (u : S) i j (d : V →₀ ℕ),
        ‖l.embedding (((sumGrid idx (raw u)).map (fun q => q.coeff d) * U) i j)‖ ≤
          (2 : ℝ) ^ aa l + c * (X * ((2 : ℝ) ^ aa l * Y + 1))) := by
  exact groupedTowerFactorialCorrection60 ρ hρ N fw
    (receiveField F p place) (fun v => vPrime (NeZero.ne place) v)
    (receive_compatible F p place) (receive_ultra F p place)
    B c enough r bad bad' Mf Ma f a H hh hc hs htwo hone hval hm hm'
    hf ha hrow hb (towerReceiveNatInv F p place)
    idx raw b aa X Y hx hy hcinf hu hl block full reg full' reg'

end Q484.Local
