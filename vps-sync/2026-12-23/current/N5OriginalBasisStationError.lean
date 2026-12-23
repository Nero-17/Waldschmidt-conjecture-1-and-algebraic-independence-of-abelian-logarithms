import Q484.Compression.BoxPhysical
import Q484.TraceNext.Envelope

namespace Q484.Compression
open Q484.Smooth Q484.Readout Q484.Tensor Q484.Corners Q484.TraceNext
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem n5EntryChange {B δ : ℝ} {x y : ℂ}
    (hd : 0 ≤ δ) (h : ‖x‖ ≤ B - δ) (he : ‖y - x‖ ≤ δ) :
    entryApprox B δ x y := by
  refine ⟨h.trans (sub_le_self _ hd),?_,by rw [norm_sub_rev]; exact he⟩
  have ht := norm_add_le (y-x) x
  rw [sub_add_cancel] at ht
  linarith only [ht,he,h]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W Λ₀ W₀ : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [Fintype Λ₀] [DecidableEq Λ₀] [Fintype W₀] [DecidableEq W₀]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

theorem n5OriginalBasisStationError {Shift Y : Type} [Fintype Y]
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
      (ε B₀ R loss : ℝ) (n T len : ℕ)
      (terms : Fin n × Bool → List (ℂ × List (Bool ⊕ Shift)))
      (corr : Fin n × Bool → Matrix X X ℂ) (out : Matrix Y X ℂ) (input : Matrix X Y ℂ),
    0 ≤ ε → 2 ≤ B₀ →
    (∀ l x y, ‖Z l x y‖ ≤ B₀ - (η+ε)) →
    (∀ l x y, ‖localErr l x y‖ ≤ ε) →
    (Fintype.card X : ℝ) ≤ B₀ → n ≤ T → len ≤ T → (T : ℝ)+1 ≤ B₀ →
    (Fintype.card ((Fin n → Bool) × Y × Y) : ℝ) ≤ B₀ →
    (∀ s, ((terms s).length : ℝ) ≤ 3*R) → 3*R ≤ B₀ →
    (∀ s, ∀ t ∈ terms s, t.2.length ≤ len) →
    (∀ s, ∀ t ∈ terms s, ‖t.1‖ ≤ B₀) →
    (∀ s x y, ‖corr s x y‖ ≤ B₀) → (∀ i x, ‖out i x‖ ≤ B₀) →
    (∀ x i, ‖input x i‖ ≤ B₀) → B₀^((2*len+7)*(T+3)) ≤ (2:ℝ)^loss →
    let V := Sum.elim (fun a => Z (.inl a) + u.U₀ (j a) - A a)
      (fun l => Z (.inr l) + localErr l)
    let F := fun M => slice (fun s => station M (terms s) + corr s) word out input
    (∀ a x y, ‖u.U₀ (j a) x y - A a x y‖ ≤ η) ∧
    (∀ a, V (.inl a) - u.U₀ (j a) = Z (.inl a) - A a) ∧
    (∀ l, V (.inr l) = Z (.inr l) + localErr l) ∧
    (∀ l x y, entryApprox B₀ (η+ε) (Z l x y) (V l x y)) ∧
    Real.sqrt (∑ a, ‖F Z a - F V a‖^2) ≤ (η+ε) * (2:ℝ)^loss := by
  letI := u.finΛ
  letI := u.decΛ
  intro e v z K err η A hc hz Z localErr ε B₀ R loss n T len terms corr out input
    hε hB₀ hZ hlocal hX hn hlen hT ha hterms hR hword hw hcorr ho hi hl V F
  have tangent (a : Bool) (x y : X) : ‖u.U₀ (j a) x y - A a x y‖ ≤ η :=
    u.tangent_error b (j a) (mask a) (hj a) H B L E U hB hL hE hU
      (hx a) ht (hc a) (hz a) x y
  have hη : 0 ≤ η := by
    rcases isEmpty_or_nonempty X with empty | inhabitedX
    · have no : IsEmpty (RetainedBox full m J × (Λ₀ × W₀ × (Fin k → Fin N))) := by
        refine ⟨fun i => ?_⟩
        have eq := Matrix.ext_iff.mpr u.hrc (e i) (e i)
        simp [Matrix.mul_apply] at eq
      have card := Fintype.card_eq_zero_iff.mpr no
      simp only [η,card,Nat.cast_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul,le_refl]
    · let x : X := Classical.choice inhabitedX
      exact (norm_nonneg _).trans (tangent false x x)
  have entry (l : Bool ⊕ Shift) (x y : X) :
      entryApprox B₀ (η+ε) (Z l x y) (V l x y) := by
    apply n5EntryChange (add_nonneg hη hε) (hZ l x y)
    cases l with
    | inl a =>
      change ‖(Z (.inl a) x y + u.U₀ (j a) x y - A a x y) - Z (.inl a) x y‖ ≤ _
      rw [add_sub_assoc,add_sub_cancel_left]
      exact (tangent a x y).trans (le_add_of_nonneg_right hε)
    | inr l =>
      change ‖Z (.inr l) x y + localErr l x y - Z (.inr l) x y‖ ≤ _
      rw [add_sub_cancel_left]
      exact (hlocal l x y).trans (le_add_of_nonneg_left hη)
  refine ⟨tangent,?_,fun _ => rfl,entry,?_⟩
  · intro a
    change Z (.inl a) + u.U₀ (j a) - A a - u.U₀ (j a) = _
    abel
  · exact weightedError Z V terms corr out input B₀ (η+ε) loss hB₀ (add_nonneg hη hε)
      hX hn hlen hT ha (fun s => (hterms s).trans hR) hword hw entry hcorr ho hi hl

#print axioms n5OriginalBasisStationError
end Q484.Compression
