import Q484.Height.MarkedChoice
import Q484.Height.PrimeGrid
import Q484.HeightGrid.Upper

namespace Q484.Height
open Q484.Main Q484.Criterion Q484.Crystal Q484.Readout Q484.Stopping Q484.Upper Filter
open scoped Classical
variable {I J : Type} [Finite I] [Finite J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]


def FrequencyCount {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [Fintype (K ≃ₐ[F] K)]
    {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ) (pool : Finset ℕ)
    [∀ l : ↥pool, Fact l.val.Prime] {N q : ℕ} [NeZero N]
    (hq : q ∣ N) (hd : ∀ l : ↥pool, l.val ∣ N)
    (eqns : Set (κ → ℤ))
    (B : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (h : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val eqns) (B l))
    (σ : (K ≃ₐ[F] K) →* CoordinateAut κ N) (r y : ℕ)
    (z : ∀ l : ↥pool, B l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns)
    (threshold : ℝ) : Prop :=
    ∀ s : Finset (K ≃ₐ[F] K), (∀ g ∈ s, g ≠ 1 ∧ FrequencyBudget
      ((samplingSubgroup e pool hq hd (fun l => pulledGraph (h l) (z l))).map
        (σ g).toAddEquiv.toAddMonoidHom)
      ((integralSolutions eqns).toAddSubgroup.map (reduceIntegral N)) (y^r)) →
      (s.card : ℝ) < threshold * (Module.finrank ℚ K : ℝ)

def MarkStable (row col : J → I) (e n : ℤ) (r : ℕ) (w : Col I J → ℂ)
    (H : ℕ → ℕ → ℤ) (j levels : ℕ → ℕ) : Prop :=
  let W := fun t => markedStage r w (H t) (stageError (Fintype.card (MarkWord I J (2*r))) (levels t)) (j t)
  ∀ᶠ t in atTop, ∀ u b, ∀ y ∈ W t, tensorAction (2*r) (markMatrix row col (e:ℂ) (n:ℂ) u b) y ∈ W t

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem markedStage_stable_of_counts (fst snd : J → I) (e n : ℤ) (hn : n ≠ 0)
    (r₀ : ℕ) (w : Col I J → ℂ) (H : ℕ → ℕ → ℤ) (ε : ℕ → ℕ → ℝ)
    (j l : ℕ → ℕ) (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (hH : ∀ᶠ t in atTop, ∀ i < j t, H t i ≤ (2:ℤ)^(l t))
    (hp : ∀ᶠ t in atTop, (pool t).Nonempty)
    (many : ∀ q : ℕ, ∀ᶠ t in atTop,
      2*(q + l t * (Fintype.card (MarkWord I J (2*r₀))+1)) ≤ (pool t).card)
    {K : Type} [Field K] [NumberField K]
    {L : ℕ → Type} [∀ t, Field (L t)] [∀ t, NumberField (L t)]
    [∀ t, Algebra K (L t)] [∀ t, IsScalarTower ℚ K (L t)]
    [∀ t, FiniteDimensional K (L t)] [∀ t, IsGalois K (L t)]
    [∀ t, Fintype (L t ≃ₐ[K] L t)]
    {N q : ℕ → ℕ} [∀ t, NeZero (N t)]
    (hq : ∀ t, q t ∣ N t) (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ N t)
    (base : MarkWord I J (2*r₀))
    (σ : ∀ t, (L t ≃ₐ[K] L t) →* CoordinateAut (MarkWord I J (2*r₀)) (N t))
    (y : ℕ → ℕ)
    (r u : ℕ → ℕ) (b x D : ℕ → ℝ) (c a : ℝ)
    (hc : 0 < c) (ha : 0 < a) (hD : Tendsto D atTop atTop)
    (bounds : ∀ᶠ t in atTop, 0 < r t ∧ 0 < y t ∧ ∀ p ∈ pool t, y t ≤ p)
    (budget : ∀ᶠ t in atTop, 8 * (r t * u t) ≤ (pool t).card ∧
      (∀ p ∈ pool t, b t ≤ 1 / (p:ℝ)) ∧ 0 ≤ x t ∧ x t ≤ 1 ∧
      x t ≤ u t * b t ∧ c * D t ^ (-a / 2) ≤ (x t / 2) ^ (r t)) :
    let F := fun t => stageForms (symmetryForms (Col I J) (2*r₀)) (pureCoordinates (2*r₀) w)
      (H t) (ε t) (j t)
    let W := fun t (p : ↥(pool t)) => reducedEquationLattice p.val (F t)
    ∀ (B : ∀ t, ∀ p : ↥(pool t), Submodule (ZMod p.val) (MarkWord I J (2*r₀) → ZMod p.val))
      [∀ t, ∀ p : ↥(pool t), Fintype (B t p →ₗ[ZMod p.val] W t p)]
      (h : ∀ t, ∀ p : ↥(pool t), IsCompl (W t p) (B t p)),
      (∀ᶠ t in atTop, ∀ p : ↥(pool t), (n : ZMod p.val) ≠ 0 ∧
        ∀ (u₀ : I → ZMod p.val × ZMod p.val) (c₀ : J → ZMod p.val),
          ∃ g : L t ≃ₐ[K] L t, ∀ y, reduceRepresentation (hd t p) (σ t) g y =
            (Matrix.of (fun i j : MarkWord I J (2*r₀) =>
              ∏ s, markFieldMatrix fst snd (e:ZMod p.val) (n:ZMod p.val) u₀ c₀
                (i s) (j s))).mulVec y) →
      (∀ᶠ t in atTop, ∀ z : ∀ p : ↥(pool t), B t p →ₗ[ZMod p.val] W t p,
        FrequencyCount base (pool t) (hq t) (hd t) (F t) (B t) (h t)
          (σ t) (r t) (y t) z (D t ^ (-a))) →
      ∀ᶠ t in atTop, ∀ u₀ c₀, ∀ v ∈ markedStage r₀ w (H t) (ε t) (j t),
        tensorAction (2*r₀) (markMatrix fst snd (e:ℂ) (n:ℂ) u₀ c₀) v ∈
          markedStage r₀ w (H t) (ε t) (j t) := by
  intro F W B _ h hρ models
  have upper := prime_upper_of_frequency base pool hq hd F B h r y D a σ
    (fun t => (Module.finrank ℚ (L t) : ℝ)) (Module.finrank ℚ K) (by
      filter_upwards [bounds] with t ht
      refine ⟨ht.1,ht.2.1,ht.2.2,?_⟩
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
        ← Module.finrank_mul_finrank ℚ K (L t), Nat.cast_mul]) models
  let ρ := fun t (p : ↥(pool t)) => reduceRepresentation (hd t p) (σ t)
  exact prime_stability fst snd e n hn (2*r₀) w H ε j l pool hH hp many
    r u b x D c a (Module.finrank ℚ K : ℝ) hc ha hD budget B h ρ (by
      intro v A he
      filter_upwards [hρ] with t ht
      intro p
      exact mark_modular_test fst snd e n hn (2*r₀) v A he (ht p).1
        (fun g y => ρ t p g y) (ht p).2) upper
 
end Q484.Height
