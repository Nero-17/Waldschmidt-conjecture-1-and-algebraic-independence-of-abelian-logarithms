import Q484.Unnumbered.AppBSitesN7
namespace Q484.Unnumbered
open Q484.Perimeter Q484.Spectral Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

abbrev appBLegSpaceN8 {I J : Type} (support : J → Set I) (A : J → Type) (i : I) :=
  ∀ j : {j : J // i ∈ support j}, A j.val

def appBLegReadN8 {I J : Type} (support : J → Set I) (A : J → Type) (i : I) :
    appBLegSpaceN8 support A i ≃ (∀ j, i ∈ support j → A j) where
  toFun x j h := x ⟨j,h⟩
  invFun x j := x j.val j.property
  left_inv x := by funext j; cases j; rfl
  right_inv x := by funext j h; rfl

def appBGroupLegsN8 {I J : Type} (support : J → Set I) (A : J → Type) :
    (∀ j, ∀ _ : support j, A j) ≃ (∀ i, appBLegSpaceN8 support A i) where
  toFun x i j := x j.val ⟨i,j.property⟩
  invFun x j i := x i.val ⟨j,i.property⟩
  left_inv x := by funext j i; cases i; rfl
  right_inv x := by funext i j; cases j; rfl

theorem appBLegsN8 {s : ℕ} {U : ℝ} (hs : 0 < s) (hu : 40 ≤ U)
    (hsU : (s : ℝ) ≤ U) {J : Type} [Fintype J]
    (support : J → Set (ChainSites s)) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hsupp : ∀ j, (support j).Nontrivial)
    (Z G : (∀ i, (appBLegSpaceN8 support A) i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ)) (hq : 0 < q)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    (M : ℝ) (hM : 0 ≤ M)
    (bound : ∀ T ∈ targets, ∀ a : ℝ, 0 < a → ∀ y : ChainSites s → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (chainPosition s U i) (chainPosition s U j)) →
      a * T.cost (ChainSites s) y (appBLegSpaceN8 support A) (fun i => (Z i : ℂ)) ≤ M) :
    let Y := originalIndicator support A (appBLegSpaceN8 support A) (appBLegReadN8 support A)
    let ρ := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
    let w := ∑ j, (log (Fintype.card (A j)) / log 2) * δ (chainPosition s U '' support j)
    ∀ K t γ : ℝ, 16*K ≤ U → 3 ≤ K → U^100 ≤ t →
      γ = (Real.sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2 →
      (log (Fintype.card (∀ i, (appBLegSpaceN8 support A) i)) / log 2) ≤ K * U^101 →
      ρ * U^101 ≤ 1 → M ≤ w - t * γ / 2 + K * U → False := by
  exact appBSitesN7 hs hu hsU support A ha hsupp (appBLegSpaceN8 support A)
    (appBLegReadN8 support A) Z G b q hZ hG hq targets ord ext terminal M hM bound

#print axioms appBLegsN8
end Q484.Unnumbered
