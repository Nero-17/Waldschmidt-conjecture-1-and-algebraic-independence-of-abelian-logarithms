import JZTowerRank
import JZTowerDeleted
namespace Q484.Local
open NumberField IsDedekindDomain MvPolynomial
open scoped NumberField

set_option maxHeartbeats 1800000 in
theorem deletedTowerCorrection60 {F W I D V S : Type} [Field F] [NumberField F]
    (ρ : ℝ) (hρ : 8 ≤ ρ) (N : ℕ) [DecidableEq D] [Fintype D] [Fintype I] [DecidableEq I]
    (fw : fullBallApproximation F)
    (K : W → Type) [∀ w, NormedField (K w)] [∀ w, Algebra F (K w)]
    (prime : W → HeightOneSpectrum (𝓞 F))
    (compat : ∀ w (x : F), ‖algebraMap F (K w) x‖ ≤ 1 → (prime w).valuation F x ≤ 1)
    (ultra : ∀ w (x y : K w), ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (T B c : ℕ) (ht : ∀ g, Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g ≤ T)
    (r : (Fin (N / ⌈ρ^60⌉₊)) → Finset (FinitePlace F))
    (Mf : (Fin (N / ⌈ρ^60⌉₊)) → FinitePlace F → ℝ) (Ma : (Fin (N / ⌈ρ^60⌉₊)) → InfinitePlace F → ℝ)
    (f : ∀ g, Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) → FinitePlace F → ℝ) (a : ∀ g, Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) → InfinitePlace F → ℝ)
    (H R : ℝ) (hh : 0 ≤ H)
    (htwo : ∀ g (l : FinitePlace F), l ∉ r g → l ((2 : F)^B) = 1)
    (hone : ∀ g l, l ∉ r g → Mf g l = 1)
    (hval : ∀ g (l : FinitePlace F), l ∈ r g → ∃ x : F, x ≠ 0 ∧ l x = Mf g l)
    (hm : ∀ g l, 1 ≤ Mf g l) (hm' : ∀ g l, 0 < Ma g l)
    (hf : ∀ g l, l ∈ r g → Real.log (Mf g l) ≤ ∑ i, f g i l)
    (ha : ∀ g l, Real.log (Ma g l) ≤ ∑ i, a g i l)
    (hrow : ∀ g i, coefficientCost (r g) (f g i) (a g i) ≤ H)
    (hb : ballThreshold F + T * H ≤ B * Real.log 2)
    (hd : ∀ w, ‖algebraMap F (K w) ((T.factorial : F)^c * (2 : F)^B)‖⁻¹ ≤ R)
    (hr : 0 ≤ R) (idx : I ≃ Σ g, Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) × D)
    (raw : S → ∀ g, Matrix (Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) × D) (Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) × D) (MvPolynomial V F))
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (X Y : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hu : ∀ g i h, ‖rowVandermonde (rowNode (s := Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) ℂ) c i h‖ ≤ X)
    (block : ∀ g u (i j : Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) × D), i.1 ≠ j.1 → raw u g i j = 0)
    {A E : Type} [Fintype A]
    (df : Fin (N / ⌈ρ^60⌉₊) → FinitePlace F → A → Finset E)
    (da : Fin (N / ⌈ρ^60⌉₊) → InfinitePlace F → A → Finset E)
    (cf : ∀ g l, (∑ z, (df g l z).card) ≤ c)
    (ca : ∀ g l, (∑ z, (da g l z).card) ≤ c)
    (support : ∀ g l, l ∉ r g → (∑ z, (df g l z).card) = 0)
    (rf : ∀ g, FinitePlace F → S → A → E → Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) → Prop)
    (ra : ∀ g, InfinitePlace F → S → A → E → Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g) → Prop)
    (finiteRows : ∀ g l, ∃ bad : Finset (Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g)),
      bad.card ≤ (∑ z, (df g l z).card) ∧
      ∀ i ∉ bad, ∀ u z, ∀ x ∈ df g l z, rf g l u z x i)
    (archRows : ∀ g l, ∃ bad : Finset (Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g)),
      bad.card ≤ (∑ z, (da g l z).card) ∧
      ∀ i ∉ bad, ∀ u z, ∀ x ∈ da g l z, ra g l u z x i)
    (hl : ∀ (g : Fin (N / ⌈ρ^60⌉₊)) (bad : Finset (Fin (Q484.HeightGrid.towerBlockLength N ⌈ρ^60⌉₊ g))),
      bad.card ≤ c → ∀ h j, ‖rowLagrange (rowNode ℂ) bad c h j‖ ≤ Y)
    (full : ∀ g (l : FinitePlace F) u d i k r, l ((raw u g (i,k) (i,r)).coeff d) ≤ Mf g l)
    (reg : ∀ g (l : FinitePlace F) u d i, (∀ z, ∀ x ∈ df g l z, rf g l u z x i) → ∀ k r,
      l ((raw u g (i,k) (i,r)).coeff d) ≤ (2 : ℝ) ^ b l)
    (full' : ∀ g (l : InfinitePlace F) u d i k r,
      ‖l.embedding ((raw u g (i,k) (i,r)).coeff d)‖ ≤ Ma g l)
    (reg' : ∀ g (l : InfinitePlace F) u d i, (∀ z, ∀ x ∈ da g l z, ra g l u z x i) → ∀ k r,
      ‖l.embedding ((raw u g (i,k) (i,r)).coeff d)‖ ≤ (2 : ℝ) ^ aa l) :
    ∃ U : Matrix I I F, ((1 - U).rank : ℝ) * ρ^60 ≤ (Fintype.card I : ℝ) * (c : ℝ) ∧ (1 - U).rank ≤ (∑ _g : (Fin (N / ⌈ρ^60⌉₊)), c * Fintype.card D) ∧
      (∀ w i j, ‖algebraMap F (K w) (U i j)‖ ≤ max 1 R) ∧
      (∀ (l : FinitePlace F) (u : S) i j (d : V →₀ ℕ),
        l (((sumGrid idx (raw u)).map (fun q => q.coeff d) * U) i j) ≤
          max (l ((2 : F) ^ B))⁻¹ ((2 : ℝ) ^ b l * (l ((T.factorial : F) ^ c))⁻¹)) ∧
      (∀ (l : InfinitePlace F) (u : S) i j (d : V →₀ ℕ),
        ‖l.embedding (((sumGrid idx (raw u)).map (fun q => q.coeff d) * U) i j)‖ ≤
          (2 : ℝ) ^ aa l + c * (X * ((2 : ℝ) ^ aa l * Y + 1)))  := by
  classical
  choose bad hfRows using finiteRows
  choose bad' haRows using archRows
  have hc := fun g l => (hfRows g l).1.trans (cf g l)
  have hcinf := fun g l => (haRows g l).1.trans (ca g l)
  refine groupedTowerCorrection60 ρ hρ N fw K prime compat ultra T B c ht
    r bad bad' Mf Ma f a H R hh hc ?_ htwo hone hval hm hm' hf ha hrow hb hd
    hr idx raw b aa X Y hx hy hcinf hu (fun g l => hl g (bad' g l) (hcinf g l))
    block full ?_ full' ?_
  · intro g l h
    exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero
      ((hfRows g l).1.trans_eq (support g l h)))
  · intro g l u d i hi
    exact reg g l u d i ((hfRows g l).2 i hi u)
  · intro g l u d i hi
    exact reg' g l u d i ((haRows g l).2 i hi u)
end Q484.Local
