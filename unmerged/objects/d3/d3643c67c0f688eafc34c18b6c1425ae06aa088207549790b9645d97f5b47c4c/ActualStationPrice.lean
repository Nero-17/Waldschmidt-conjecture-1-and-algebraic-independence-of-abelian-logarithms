import Q484.SignedFull.OrbitPrice
import Q484.SignedFull.LocalizedOrbit
namespace Q484.MovingCompare
open Q484.Compression Q484.Smooth Q484.Tensor Q484.Readout Q484.Scales Filter
open Q484.Quant Q484.Spectral Q484.CompareFull
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 8192
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  [Algebra F K] [IsScalarTower ℚ F K] (τ : K →ₐ[ℚ] ℂ) (γ : K ≃ₐ[F] K)


def stationPrice {Ξ : Type} (R cap : ℝ)
    (fit : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → Prop)
    (H b N steps ca ci ch : ℕ) (U V size err mat : ℝ) (cost rank : Ξ → ℕ) : Prop :=
  fit H b N steps ca ci ch U V size err ∧ mat = cap ∧
  (∀ a, rank a ≤ ⌊((H*N^b : ℕ):ℝ) / R^3⌋₊) ∧
  (∀ a, cost a ≤ ⌊((H*N^b : ℕ):ℝ) / R^3⌋₊)

theorem stationRankBudget {seq : ℕ → ℕ} (hm : Tendsto seq atTop atTop) (K : ℝ) :
    ∀ᶠ i in atTop, let y := smoothR (seq i)
                    2*(⌈2*y⌉₊:ℝ)^3*K ≤ y^30 := by
  filter_upwards [(smooth_top.comp hm).eventually (eventually_ge_atTop (max 1 (54*K)))] with i hi
  let y := smoothR (seq i)
  have h : max 1 (54*K) ≤ y := hi
  obtain ⟨hy,hK⟩ := max_le_iff.mp h
  have hc : (⌈2*y⌉₊:ℝ) ≤ 3*y := by
    have h' := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 2*y by linarith)
    linarith
  change 2*(⌈2*y⌉₊:ℝ)^3*K ≤ y^30
  by_cases hk : 0 ≤ K
  · calc
      _ ≤ 2*(3*y)^3*K := by gcongr
      _ = y^3*(54*K) := by ring
      _ ≤ y^3*y := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = y^4 := by ring
      _ ≤ y^30 := pow_le_pow_right₀ hy (by decide)
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hk)).trans (by positivity)

theorem actualStationPrice {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ)
    (dim : ℕ) {η : ℝ} (hη : 0 < η) (C c z : ℝ) (hz : 0 ≤ z) :
    ∀ᶠ i in atTop, ∀ n₀ : ℕ, 0 < n₀ → n₀ ≤ dim →
      let R := smoothR (m i)
      let A := auxU k (m i)
      ∀ (σ Ξ X D₀ κ W : Type) [Fintype σ] [DecidableEq σ]
        (g m₀ J d₀ N : ℕ) (full : Finset σ) (q : Fin n₀ → ℕ)
        [Fintype X] [DecidableEq X] [Fintype D₀] [DecidableEq D₀]
        [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
        [∀ j, NeZero (N * q j)] (u : BoxInputs Ξ X D₀ κ W g m₀ J d₀ N full q)
        (U : Fin k → ℕ) (V : ↥full → Fin n₀ → ℕ)
        (a : ℝ) {b : ℕ} (v : Fin n₀ → Fin b → ℤ),
        (∀ l s r w e, (u.x l s r w e).natAbs ≤ ∏ t, U t) →
        (∀ w e j t, (u.Δ w e j t).natAbs ≤ V j t) →
        N = (m i)^k → q = sideMultiplier (fun j => ‖v j‖) (D i) (a*k) η →
        (∀ t, (U t : ℝ) ≤ (m i : ℝ) * (D i : ℝ)^a * R^C) →
        (Fintype.card κ : ℝ) ≤ R^c →
        (∀ j t, (V j t : ℝ) ≤ ‖v t‖) →
        2 ≤ A → full.card ≤ A → 1 + n₀ ≤ A^500 →
        (∀ t, v t ≠ 0) → 0 ≤ a →
        (D i : ℝ)^(η + a*k*(n₀ : ℝ)) * (∏ j, ‖v j‖) ≤ (d₀ : ℝ) →
        ∀ P : ℝ, 0 ≤ P →
        (∀ w e j, j ∈ fullᶜ → ‖u.proper w e j‖ ≤ P) →
        (∀ w e p, (u.scalar w e p).re = 0) →
        (Fintype.card D₀ : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        (Fintype.card W : ℝ) ≤ (2 : ℝ) ^ ((m i : ℝ) * R ^ z) →
        (Fintype.card κ : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        ((∏ t, U t : ℕ) : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        (N : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        P ≤ (2 : ℝ) ^ (R ^ z) →
        (full.card : ℝ) ≤ (m i : ℝ) * R ^ z →
        ((fullᶜ).card : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        (g : ℝ) ≤ R ^ z →
        (J : ℝ) ≤ (m i : ℝ) * R ^ z →
        ∀ Pwide : ℝ, (m i:ℝ) ≤ Pwide →
        (∀ ξ L, u.letter ξ = .inl L → ∀ i' j, ‖L i' j‖ ≤ (2 : ℝ) ^ (Pwide * R ^ z)) →

        ∀ (Z : Ξ → Matrix X X K) (n r : ℕ) (x : ℝ)
          (digits : Fin (n*r) × Bool → ℤ → List Ξ) (err : ℕ),
        (err:ℝ)*R^3 ≤ Fintype.card X →
        ∀ (fit : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → Prop) (H b₀ N₀ steps : ℕ),
        Fintype.card X = H*N₀^b₀ →
        (∀ C₀ : ℝ, (∀ j a i' l, ‖u.M j a i' l‖ ≤ C₀) →
          ∃ w : OrbitLetters τ γ x Z digits, fit H b₀ N₀ steps
            (Fintype.card w.A) (Fintype.card w.I) (Fintype.card w.H) w.U w.V w.digitSize w.digitError ∧
          w.matrixSize = C₀ ∧ (∀ a, (w.error a).rank ≤ err) ∧ (∀ a, w.cost a = u.cost a)) →
        orbitGoal τ γ x digits (stationPrice R ((2:ℝ)^(Pwide*R^(3*z+1))) fit) X Z H b₀ N₀ steps := by
  filter_upwards [actualOrbitCosts τ γ h k dim hη C c z hz] with i hi
  intro n₀ hn hd R A σ Ξ X D₀ κ W _ _ g m₀ J d₀ N full q _ _ _ _ _ _ _ _ _ _ u U V a b v
    hoff hΔ hN hq hU hκ hV hA hf hdim hv ha hvol P hP hp hs hD hW hκ' hB hn' hp' hf' hg hk hJ
    Pwide hwide hleft Z n r x digits err he fit H b₀ N₀ steps hcard finish
  have got := hi n₀ hn hd σ Ξ X D₀ κ W g m₀ J d₀ N full q u U V a v
    hoff hΔ hN hq hU hκ hV hA hf hdim hv ha hvol P hP hp hs hD hW hκ' hB hn' hp' hf' hg hk hJ
    Pwide hwide hleft Z n r x digits err he
    (fun w => fit H b₀ N₀ steps (Fintype.card w.A) (Fintype.card w.I) (Fintype.card w.H)
      w.U w.V w.digitSize w.digitError) finish

  unfold orbitGoal stationPrice
  rw [← hcard]
  exact got

#print axioms actualStationPrice
end Q484.MovingCompare

