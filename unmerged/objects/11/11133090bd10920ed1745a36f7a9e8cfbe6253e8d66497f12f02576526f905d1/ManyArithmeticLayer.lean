import Q484.JointCrystal.ManyRealCostUnramified
import Q484.JointCrystal.ManyArithmeticPrice
namespace Q484.JointCrystal
open NumberField Module Q484.Readout Q484.Criterion Q484.Smooth Q484.Tensor

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
   {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem many_arithmetic_layer {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L]
    {ι : Type} {H : ι → Type} [∀ i, AddCommGroup (H i)] [∀ i, DistribMulAction (L ≃ₐ[K] L) (H i)]
    (F : IntermediateField K L) [NumberField F]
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
    (Q : ∀ i, H i)
    (fixed : ∀ j, ∀ g : L ≃ₐ[K] L, g • (N • Q j) = N • Q j)
    (ker : F.fixingSubgroup = ⨅ j, Q484.Division.divStabilizer K L N (Q j))
    (support : ∀ j, ∀ D₀ : IntermediateField K L, ∀ [NumberField D₀],
      D₀ = IntermediateField.fixedField (Q484.Division.markedStabilizer K L N (Q j)) →
      Q484.Division.unramifiedOutside K D₀ (S ∪ N.primeFactors))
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
  exact many_arithmetic_price (E := E) (F := ↥F) i hi q t htpos d term a₀ good hgood hconj P R B C D hp hr
    hsmall cover hm S hS hL hN hn hd (many_real_cost_unramified (G := H) F Q fixed ker hN support) hlog hq

end Q484.JointCrystal


