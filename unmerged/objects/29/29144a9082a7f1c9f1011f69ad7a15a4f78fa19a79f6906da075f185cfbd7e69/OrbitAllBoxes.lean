import Q484.MovingCompare.OrbitBox

namespace Q484.Signed
open Q484.MovingCompare Q484.Upper Q484.Tensor Q484.Compression Q484.Quant Q484.Smooth Q484.Spectral Q484.Readout
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s : ℕ}
    {X : Type} [Fintype X] [DecidableEq X]

theorem orbit_of_all_boxes {Ξ σ D κ W : Type}
    [Fintype σ] [DecidableEq σ] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W]
    {k M J d₀ N n₀ : ℕ} [NeZero N] {full : Finset σ}
    {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]
    (u : BoxInputs Ξ X D κ W k M J d₀ N full q) (hd₀ : 0 < d₀)
    (τ : K →ₐ[ℚ] ℂ) (g : K ≃ₐ[F] K) (x : ℝ)
    (Z : Ξ → Matrix X X K) (digits : Fin (m*s) × Bool → ℤ → List Ξ)
    (B δ C : ℝ) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (r : ℕ)
    (hsplit : ∀ a, ∃ L E : Matrix X X ℂ, (Z a).map (orbitEmbedding τ g) = u.U₀ a + L + E ∧
      L.rank ≤ r ∧ (∀ j y, ‖u.U₀ a j y‖ ≤ B) ∧ ∀ j y, ‖E j y‖ ≤ δ)
    (hblock : ∀ a b j y, ‖u.M a b j y‖ ≤ C) :
    let A := (↥full → AddChar (faceBox (fun i => N*q i)) ℂ) × (↥full → D)
    let I := ↥full → Fin (tileRows d₀ (∏ i, q i))
    let H := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    ∃ v : OrbitLetters τ g x Z digits, Fintype.card v.A = Fintype.card A ∧
      Fintype.card v.I = Fintype.card I ∧ Fintype.card v.H = Fintype.card H ∧
      v.U = max 0 u.bound ∧ v.V = max 0 u.bound ∧
      v.digitSize = B+δ ∧ v.digitError = δ ∧ v.matrixSize = C ∧
      (∀ a, (v.error a).rank ≤ r) ∧ (∀ a, v.cost a = u.cost a) := by
  intro A I H
  have hrows : 0 < tileRows d₀ (∏ i, q i) := by
    have hc := tileRows_cover d₀ (∏ i, q i) (Finset.prod_pos fun i _ => u.hq i)
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_mul] at hc
    omega
  letI : Nonempty I := ⟨fun _ => ⟨0, hrows⟩⟩
  obtain ⟨i,p,hip,hi,hp,hgrid⟩ := u.grid (le_max_right 0 _)
  choose L E he hr hcore herr using hsplit
  let v : OrbitLetters τ g x Z digits :=
    { A := A, I := I, H := H, core := u.U₀, error := L, ε := E, i := i, p := p, hip := hip,
      M := u.M, cost := u.cost, digitSize := B+δ, digitError := δ, matrixSize := C,
      hDigit := hB.trans (le_add_of_nonneg_right hδ), hError := hδ,
      split := by
        intro t z _ a _
        exact ⟨he a,fun b c => ⟨(hcore a b c).trans (le_add_of_nonneg_right hδ),
          (norm_add_le _ _).trans (add_le_add (hcore a b c) (herr a b c)), herr a b c⟩⟩
      grid := by
        intro t z _ a _
        simpa using hgrid [a]
      hM := fun _ _ _ a _ => hblock a
      U := max 0 u.bound, V := max 0 u.bound, hU := hi, hV := hp }
  exact ⟨v,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hr,fun _ => rfl⟩
end Q484.Signed

