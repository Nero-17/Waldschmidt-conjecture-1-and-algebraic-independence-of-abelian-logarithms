import Q484.JointCrystal.ManyArithmeticPrice
import Q484.JointCrystal.ManyActualEntryResidues
import Q484.Quant.SmallDisc
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal NumberField Module Q484.Readout Q484.Criterion Q484.Smooth Q484.Tensor

variable {U V F : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [Field F] [NumberField F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem many_arithmetic_site {K : Type} [Field K] [NumberField K] [Algebra K F]
    [FiniteDimensional K F] [IsGalois K F] [IsScalarTower ℚ K F] [Algebra K ℂ] (i : K) (hi : i ^ 2 = -1) (q t : ℕ) (htpos : 0 < t)
    {S₀ : Type} [Fintype S₀] [DecidableEq S₀] (h : ℕ)
    (T : Ideal (RingOfIntegers F) → U → V → Words S₀ h → F)
    (v : Ideal (RingOfIntegers F)) (a₀ : Option (Letter S₀) → Fin (t*((0+1)*(2*h+1))+1))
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
    let M := (manyWordTerm T (manyWordPolynomial F h) v).map (MvPolynomial.eval fun u => gridNode F (a₀ u))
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
  intro M A G hG clears hden coord hc X Y site δ hd0 hd1 he bad budget z
  exact many_arithmetic_price i hi q t htpos (2*h+1) (manyWordTerm T (manyWordPolynomial F h) v)
    a₀ good hgood hconj P R B C D hp hr hsmall cover hm S hS hL hN hn hd hu hlog hq
    G hG clears hden coord hc X Y site hd0 hd1 he bad budget z

end Q484.JointCrystal
