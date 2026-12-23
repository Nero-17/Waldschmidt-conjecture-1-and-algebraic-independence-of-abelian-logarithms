import N5OriginalBasisStationError
import Q484.TraceNext.Rectangular
namespace Q484.Compression
open Q484.Smooth Q484.Readout Q484.Tensor Q484.Corners Q484.TraceNext
open Q484.ExtensionsFull Q484.TraceFull Q484.General Q484.Spectral Q484.Criterion
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W Λ₀ W₀ : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [Fintype Λ₀] [DecidableEq Λ₀] [Fintype W₀] [DecidableEq W₀]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

-- N5 两支在原基误差后调用此引理，N5Rank 须给出下面的逐字母 hletter，
-- N5Precision 须给出 htol，实际链的读出和尺寸参数由两支各自代入。
theorem n5ExplicitPerturbedRawModel {Shift Core Aux Rep : Type}
    [Fintype Core] [DecidableEq Core] [Fintype Aux] [DecidableEq Aux]
    [Fintype Rep] [DecidableEq Rep] {h d r s : ℕ}
    (sample : SliceArray h d r s ℂ)
    (b : (Λ₀ × W₀) ≃ ((↥full → u.Λ) × W))
    (j : Bool → Ξ) (mask : Bool → Finset (Fin k))
    (hj : ∀ a, u.letter (j a) = .inr (mask a))
    (H : ↥full → Fin n₀ → ℂ) (B L E U : ℝ)
    (hB : 0 ≤ B) (hL : 1 ≤ L) (hE : 0 ≤ E) (hU : 0 ≤ U)
    (hx : ∀ a i w r, ‖(u.x (j a) (mask a) i w r : ℂ)‖ ≤ U)
    (ht : ∀ w a l, ‖gridLabelB full u.B₀ l (u.Δ w a l) -
      gridLabelB full H l (u.Δ w a l)‖ ≤ E) :
    letI := u.finΛ
    letI := u.decΛ
    let e := reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b
    let v := fun Z w a (t : ↥full → u.Λ) => atomPhase full (gridLabelA full u.v₀) (gridLabelB full Z)
      (u.Δ w a) (u.proper w a) (u.scalar w a (fun l => (u.e (t l)).1)) t
    let z := fun a (p : Λ₀ × W₀ × (Fin k → Fin N)) =>
      let y := b (p.1,p.2.1)
      (∑ r, (u.x (j a) (mask a) p.2.2 y.2 r : ℂ) • v H y.2 r) y.1
    let K := J + full.card * (m-1)
    let err := (Fintype.card κ : ℝ) * (U * E)
    let η := (Fintype.card (RetainedBox full m J × (Λ₀ × W₀ × (Fin k → Fin N))) : ℝ)^2 *
      u.a₁ * u.b₁ * (B * K * (max 1 ((Fintype.card σ : ℝ) * (L+err)))^K * err)
    let A := fun a => u.C.submatrix id e *
      Matrix.blockDiagonal (fun p => retainedMatrix full m J (polyMul
        (phaseCoupling K (fun l => Complex.exp (z a p).1 * expWeight l)
          (phaseLinear (z a p).2)))) * u.R.submatrix e id
    (∀ a p, ‖Complex.exp (z a p).1‖ ≤ B) →
    (∀ a p i, ‖(z a p).2 i‖ ≤ L) →
    ∀ (Z : Bool ⊕ Shift → Matrix X X ℂ) (localErr : Shift → Matrix X X ℂ)
      (ε B₀ R loss : ℝ) (T len : ℕ)
      (terms : Fin (d*s) × Bool → List (ℂ × List (Bool ⊕ Shift)))
      (corr : Fin (d*s) × Bool → Matrix X X ℂ) (out : Matrix (sliceEndpoint h d r s) X ℂ) (input : Matrix X (sliceEndpoint h d r s) ℂ),
    0 ≤ ε → 2 ≤ B₀ →
    (∀ l x y, ‖Z l x y‖ ≤ B₀ - (η+ε)) →
    (∀ l x y, ‖localErr l x y‖ ≤ ε) →
    (Fintype.card X : ℝ) ≤ B₀ → d*s ≤ T → len ≤ T → (T : ℝ)+1 ≤ B₀ →
    (Fintype.card ((Fin (d*s) → Bool) × sliceEndpoint h d r s × sliceEndpoint h d r s) : ℝ) ≤ B₀ →
    (∀ s, ((terms s).length : ℝ) ≤ 3*R) → 3*R ≤ B₀ →
    (∀ s, ∀ t ∈ terms s, t.2.length ≤ len) →
    (∀ s, ∀ t ∈ terms s, ‖t.1‖ ≤ B₀) →
    (∀ s x y, ‖corr s x y‖ ≤ B₀) → (∀ i x, ‖out i x‖ ≤ B₀) →
    (∀ x i, ‖input x i‖ ≤ B₀) → B₀^((2*len+7)*(T+3)) ≤ (2:ℝ)^loss →
    let V := Sum.elim (fun a => Z (.inl a) + u.U₀ (j a) - A a)
      (fun l => Z (.inr l) + localErr l)
    ∀ (i : Matrix ((Core × Aux) × Rep) X ℂ) (p : Matrix X ((Core × Aux) × Rep) ℂ)
      (M : Bool ⊕ Shift → Aux → Matrix Core Core ℂ) (Y widthScale tolerance : ℝ),
    p * i = 1 →
    sample = sliceMatrix (fun t => station Z (terms t) + corr t) word out input →
    (∀ x y, ‖p x y‖ ≤ Y) → (∀ x y, ‖i x y‖ ≤ Y) →
    (∀ t a x y, ‖station (fun l => M l a) (terms t) x y‖ ≤ Y) →
    ((Fintype.card ((Core × Aux) × Rep) - Fintype.card X : ℕ):ℝ) * R^3 ≤
      Fintype.card ((Core × Aux) × Rep) →
    (∀ l, ((i * V l * p - repeatedBlock Rep (Matrix.blockDiagonal (M l))).rank : ℝ)
      * R^3 ≤ Fintype.card ((Core × Aux) × Rep)) →
    (∀ t, 2 * ((corr t).rank : ℝ) * widthScale ≤ Fintype.card ((Core × Aux) × Rep)) →
    1 ≤ R → (len : ℝ) ≤ R → 0 < widthScale → 12 * widthScale ≤ R →
    B₀^((2*len+7)*(T+3)) ≤ Y → (η+ε) * (2:ℝ)^loss ≤ tolerance →
    let width := ⌊(Fintype.card ((Core × Aux) × Rep) : ℝ) / widthScale⌋₊
    RawModel (Fin (Fintype.card Core)) (Fin (Fintype.card Rep)) h d r s (Fintype.card Aux)
      width (Y^10) 0 (sliceMatrix (fun t => station V (terms t) + corr t) word out input) ∧
    RawModel (Fin (Fintype.card Core)) (Fin (Fintype.card Rep)) h d r s (Fintype.card Aux)
      width (Y^10) tolerance sample := by
  letI := u.finΛ
  letI := u.decΛ
  intro e v z K err η A hc hz Z localErr ε B₀ R loss T len terms corr out input
    hε hB₀ hZ hlocal hX hn hlen hT ha hterms hR hword hw hcorr ho hi hl V
    i p M Y widthScale tolerance hip hread hp hin hcore hextra hletter hcost hr hkr
    hscale hwR hy htol width
  obtain ⟨_, _, _, entry, dist⟩ := n5OriginalBasisStationError u b j mask hj H B L E U
    hB hL hE hU hx ht hc hz Z localErr ε B₀ R loss (d*s) T len terms corr out input
    hε hB₀ hZ hlocal hX hn hlen hT ha hterms hR hword hw hcorr ho hi hl
  have h1 : 1 ≤ B₀ := by linarith only [hB₀]
  have hY : B₀^(2*len+4) ≤ Y := (pow_le_pow_right₀ h1
    (by nlinarith : 2*len+4 ≤ (2*len+7)*(T+3))).trans hy
  have hb : B₀ ≤ Y := (le_self_pow₀ h1 (by omega : 2*len+4 ≠ 0)).trans hY
  have hv := fun t x y => (stationBound V (terms t) (corr t) B₀ len hB₀ hX
    ((hterms t).trans hR) (hword t) (hw t) (fun l a b => (entry l a b).2.1)
    (hcorr t) x y).trans hY
  have hwidth := station_rank_width i p V M terms corr R widthScale hr hscale hwR hterms
    (fun t w hmem => (Nat.cast_le.mpr (hword t w hmem)).trans hkr) hextra hletter hcost
  have run := chainRaw V terms corr out input i p hip M Y width (hB₀.trans hb)
    (hX.trans hb) hv (fun x y => (ho x y).trans hb) (fun x y => (hi x y).trans hb)
    hp hin hcore hwidth
  refine ⟨run _ 0 (by intro a b; simp), run _ _ ?_⟩
  intro a b
  rw [hread]
  exact entryTransfer (fun t => station Z (terms t) + corr t)
    (fun t => station V (terms t) + corr t) out input (dist.trans htol) a b

#print axioms n5ExplicitPerturbedRawModel
end Q484.Compression
