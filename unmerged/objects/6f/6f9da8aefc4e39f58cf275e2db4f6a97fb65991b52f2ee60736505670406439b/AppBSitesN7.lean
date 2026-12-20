import Q484.Unnumbered.AppBPath
import Q484.Unnumbered20.NormalStationTree
import Q484.Spectral.StationEmbedding
namespace Q484.Unnumbered
open Q484.Perimeter Q484.Spectral Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem appBSitesN7 {s : ℕ} {U : ℝ} (hs : 0 < s) (hu : 40 ≤ U)
    (hsU : (s : ℝ) ≤ U) {J : Type} [Fintype J]
    (support : J → Set (ChainSites s)) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hsupp : ∀ j, (support j).Nontrivial)
    (D : ChainSites s → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) (hq : 0 < q)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (M : ℝ) (hM : 0 ≤ M)
    (bound : ∀ T ∈ targets, ∀ a : ℝ, 0 < a → ∀ y : ChainSites s → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (chainPosition s U i) (chainPosition s U j)) →
      a * T.cost (ChainSites s) y D (fun i => (Z i : ℂ)) ≤ M) :
    let Y := originalIndicator support A D read
    let ρ := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
        let w := ∑ j, (log (Fintype.card (A j)) / log 2) * δ (chainPosition s U '' support j)
    ∀ K t γ : ℝ, 16*K ≤ U → 3 ≤ K → U^100 ≤ t →
      γ = (Real.sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2 →
      (log (Fintype.card (∀ i, D i)) / log 2) ≤ K * U^101 →
      ρ * U^101 ≤ 1 → M ≤ w - t * γ / 2 + K * U → False := by
  intro Y ρ w K t γ hk hK ht hg hd he hm
  obtain ⟨L,tree,hl⟩ := Q484.Unnumbered20.normal_station_tree hs hu hsU
  refine uniform_path_contradiction (chainPosition s U) (chainPosition_injective hs hu hsU)
    support A ha hsupp D read Z G b q hZ hG hq targets ord ext terminal M L tree hM bound
    U K t γ (by linarith) hk (hl.trans hK) ht hg ?_ ?_ hm
  · unfold siteDiameter
    rw [stationDiameter hs hu hsU, one_mul]
    have hcard (F' F : Fintype (∀ i, D i)) :
        log (@Fintype.card (∀ i, D i) F') / log 2 ≤ K * U^101 →
        log (@Fintype.card (∀ i, D i) F) / log 2 ≤ K * U^101 := by
      rw [Subsingleton.elim F F']
      exact id
    exact hcard _ _ hd
  · have herr (F' F : Fintype (∀ i, D i)) :
        (log (1+3*(@frob _ F' (Y-Z-G) / @frob _ F' Y)) / log 2 +
          (b : ℝ) / (b + (q : ℝ))) * U^101 ≤ 1 →
        (log (1+3*(@frob _ F (Y-Z-G) / @frob _ F Y)) / log 2 +
          (b : ℝ) / (b + (q : ℝ))) * U^101 ≤ 1 := by
      rw [Subsingleton.elim F F']
      exact id
    exact herr _ _ he

#print axioms appBSitesN7
end Q484.Unnumbered
