import Q484.HeightGrid.OrbitUnramified
import Q484.JointCrystal.ManyArithmeticDisc
namespace Q484.JointCrystal
open NumberField Module Q484.Readout Q484.Criterion Q484.Smooth Q484.Tensor

variable {U V F : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [Field F] [NumberField F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem many_arithmetic_price {K : Type} [Field K] [NumberField K] [Algebra K F]
    [FiniteDimensional K F] [IsGalois K F] [IsScalarTower ℚ K F] [Algebra K ℂ] (i : K) (hi : i ^ 2 = -1) (q t : ℕ) (htpos : 0 < t)
    {W : Type} [Fintype W] [DecidableEq W] (d : ℕ)
    (term : Matrix U V (MvPolynomial W F)) (a₀ : W → Fin (t*((0+1)*d)+1))
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (hgood : ∀ φ : F →ₐ[K] ℂ, good (φ.restrictScalars ℚ))
    (hconj : ∀ σ, good σ → good (conjEmbedding σ))
    (P R B C D : ℝ) (hp : 0 < P) (hr : 2 ≤ R)
    (hsmall : R ^ (-C) * (finrank ℚ K : ℝ) < 2)
    (cover : DiscCover F)
    {m k e N : ℕ} (hm : 0 < m) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hL : Q484.Division.divisionBoundConstant K S ≤ (m : ℝ))
    (hN : 0 < N) (hn : N ≤ m ^ k) (hd : finrank K F ≤ N ^ e)
    (hu : Q484.Division.unramifiedOutside K F (S ∪ N.primeFactors))
    (hlog : ((2 * (k * (e+1) + 1) : ℕ) : ℝ) * Real.logb 2 (m : ℝ) ≤ P * R ^ (B - 1) / 3)
    (hq : (q : ℝ) ≤ P * R ^ (B - 1) / 3) :
    let M := term.map (MvPolynomial.eval fun u => gridNode F (a₀ u))
    let A := fun j : (Fin t → U) × (Fin t → V) => pathTensor M j.1 j.2
    ∀
    (G : Ideal (RingOfIntegers F)) (hG : G ≠ ⊥)
    (clears : ∀ u v, IdealClears G (M u v))
    (hden : (t : ℝ) * (Real.logb 2 (Ideal.absNorm G : ℝ) / (finrank ℚ F : ℝ)) ≤ P * R ^ (B - 1) / 3)
    (coord : U → V → E →L[ℂ] ℂ) (hc : ∀ u v, ‖coord u v‖ ≤ 1)
    (X Y : (F →ₐ[ℚ] ℂ) → E)
    (site : ∀ (σ : F →ₐ[ℚ] ℂ) r c, σ (M r c) = coord r c (X σ))
    {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1)
    (he : ∀ i ∈ Finset.univ.filter good, ‖X i - Y i‖ ≤ δ)
    (bad : (∑ i ∈ Finset.univ.filter (fun j => ¬ good j),
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) * ‖X i‖ ^ t) ≤
      (2 : ℝ) ^ (P * R ^ (B - 1)))
    (budget : (∑ i ∈ Finset.univ.filter good,
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) *
        (t * δ * (‖X i‖ + 1) ^ t)) ≤
      (2 : ℝ) ^ (-(P * R ^ D) + 2 * P * R ^ (B - 1))) (b : F),
    ∃ a : F, a - b ∈ sampleShift q (Q484.Upper.nodeRing F) A ∧
      ‖rawVector a A - ∑ σ ∈ Finset.univ.filter good, σ a • sampleTensorFrob coord t (Y σ)‖ ≤
      (2 : ℝ) ^ (-(P * R ^ B) + P * R ^ (B - 1)) +
      (2 : ℝ) ^ (-(P * R ^ D) + P * R ^ (B + C + 2) + 2 * P * R ^ (B - 1)) ∧
      ∀ τ ∈ Finset.univ.filter good, ‖τ a‖ ≤ (2 : ℝ) ^ (P * R ^ (B + C + 2)) := by
  intro M A G hG clears hden coord hc X Y site δ hd0 hd1 he bad budget b
  have fieldBound := (Q484.Height.orbit_division_cost K F S N e hN hd hS hu).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg N) (Nat.cast_le.mpr hn) (e+1))
      (Q484.Division.divisionBoundConstant_pos K S).le)
  refine many_arithmetic_disc_select i hi q t htpos d term a₀ good hgood hconj
    P R B C D _ hp hr hsmall le_rfl cover hm hL fieldBound G hG clears ?_
    coord hc X Y site hd0 hd1 he bad budget b
  linarith only [hlog,hq,hden]

end Q484.JointCrystal
