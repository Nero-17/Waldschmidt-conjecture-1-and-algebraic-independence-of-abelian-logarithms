import Q484.Unnumbered20.NormalRound
namespace Q484.Unnumbered20
open Q484.Perimeter Q484.Spectral Q484.Tensor Q484.Criterion Q484.Unnumbered Real
open scoped Classical
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem wide_path_gap {U K t γ : ℝ} (hu : 2 ≤ U) (hk : K ≤ U^3) (ht : U^100 ≤ t)
    (hg : γ = (Real.sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2) :
    K*U + 3*K < t*γ/2 := by
  have hu' : 1 ≤ U := by linarith
  have hp : 0 < U := by linarith
  have h3 : U^3 ≤ U^4 := pow_le_pow_right₀ hu' (by decide)
  have h4 : 32 * U^4 ≤ U^60 := by
    calc
      _ ≤ U^5 * U^4 := mul_le_mul_of_nonneg_right
        ((by norm_num : (32:ℝ) = (2:ℝ)^5).le.trans (pow_le_pow_left₀ (by norm_num) hu 5)) (by positivity)
      _ = U^(5+4 : ℕ) := (pow_add _ _ _).symm
      _ ≤ U^60 := pow_le_pow_right₀ hu' (by decide)
  have hK : K * U ≤ U^4 := (mul_le_mul_of_nonneg_right hk hp.le).trans_eq (by ring)
  apply lt_of_lt_of_le _ (pathSaving U t γ hu' ht hg)
  linarith only [h4, hK, hk, h3, show 0 < U^4 by positivity]
theorem uniform_normal_wide {S J : Type} [Fintype S] [Nontrivial S] [Fintype J]
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nontrivial)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) (hq : 0 < q)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (base overhead L tol Dhalf : ℝ) (tree : TreeSpan p Set.univ L)
    (hM : 0 ≤ base + overhead)
    (models : ∀ f, targetImages targets f → ∀ (Q : OrdinarySystem S) (t : ℝ),
      ProbeNormal f.cost p Q t → 0 < t →
      Nonempty (ModelData (∀ i, D i) Z
        (t * (log (Q.value D (fun i => (Z i : ℂ))) / log 2)) base overhead))
    (hb : 0 < (b : ℝ)) (hD : 0 < Dhalf) (hbq : (b : ℝ) * Dhalf ≤ q) :
    let Y := originalIndicator support A D read

    let w := ∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)
    ∀ U K t γ : ℝ, 2 ≤ U → K ≤ U^3 → L ≤ K → U^100 ≤ t →
      γ = (Real.sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2 →
      siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2) ≤ K * U^101 →
      frob (Y-Z-G) / frob Y ≤ tol →
      ((3 / log 2) * tol + Dhalf⁻¹) * U^101 ≤ 1 →
      base ≤ w - t * γ / 2 → overhead ≤ K * U → False := by
  intro Y w U K t γ hu hk hl ht hg hd hr he hbase hover
  have err := add_le_add
    (alpha_le _ _ (div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) hr)
    (beta_le _ _ _ hb hD hbq)
  exact uniform_chain_contradiction p hp support A ha hs D read Z G b q hZ hG hq
    targets ord ext terminal (base + overhead) L tree hM
    (positive_normal_cost p D Z targets ord ext base overhead hM models)
    U K (t*γ/2) hu hl hd
    ((mul_le_mul_of_nonneg_right err (pow_nonneg (show 0 ≤ U by linarith) 101)).trans he)
    (add_le_add hbase hover) (wide_path_gap hu hk ht hg)


#print axioms uniform_normal_wide
end Q484.Unnumbered20

