import N5OriginalBasisStationError
import Q484.Compression.GlobalAtomSize
import Q484.Compression.TangentPrecision
namespace Q484.Compression
open Q484.Smooth Q484.Readout Q484.Tensor Q484.Corners Q484.TraceNext
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem directionPrecision (a c U M L t : ℝ) (d K : ℕ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hu : 0 ≤ U) (hm : 0 ≤ M)
    (hl : 1 ≤ L) (ht : 0 < t) :
    let ε := min 1 t / ((1+a*K * (max 1 ((d : ℝ)*(L+1)))^K)*(1+c*U*M))
    let r := c * (U * (M * ε))
    0 < ε ∧ a * ((1:ℝ) * K * (max 1 ((d : ℝ)*(L+r)))^K * r) ≤ t := by
  intro ε r
  have h := tangent_precision (mul_nonneg ha (Nat.cast_nonneg K))
    (zero_le_one.trans hl) (mul_nonneg (mul_nonneg hc hu) hm) ht d K
  have he : 0 < ε := h.1
  have hr : 0 ≤ r := mul_nonneg hc (mul_nonneg hu (mul_nonneg hm he.le))
  have eq : r = c * U * M * ε := by simp only [r, mul_assoc]
  refine ⟨he, ?_⟩
  simpa only [one_mul, mul_assoc] using (h.2 r hr eq.le).2

private theorem directionLoss (τ loss η : ℝ)
    (h : η ≤ τ / (2 * (2:ℝ)^loss)) :
    (η + τ / (2 * (2:ℝ)^loss)) * (2:ℝ)^loss ≤ τ := by
  have hp : 0 < (2:ℝ)^loss := by positivity
  refine (mul_le_mul_of_nonneg_right (add_le_add h (le_refl (τ / (2 * (2:ℝ)^loss)))) hp.le).trans ?_
  rw [← two_mul, mul_comm (2:ℝ) (τ / _), mul_assoc, div_mul_cancel₀ _ (by positivity)]
  <;> exact le_rfl

private theorem directionGrid {n : ℕ} (x : Fin n → ℤ) (a b : Fin n → ℂ)
    {M ε : ℝ} (he : 0 ≤ ε) (hx : (∑ i, ‖(x i : ℂ)‖) ≤ M)
    (hd : ∀ i, ‖a i - b i‖ ≤ ε) :
    ‖(∑ i, (x i : ℂ) * a i) - ∑ i, (x i : ℂ) * b i‖ ≤ M * ε := by
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hx he)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (hd i) (norm_nonneg _)

-- Evaluate the two sums at the same point before comparing their summands.
private theorem directionAtomSize {σ Λ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ]
    {n N : ℕ} [NeZero N] (full : Finset σ)
    (v : ↥full → Λ → Fin n → ZMod N) (H : ↥full → Fin n → ℂ)
    (δ : κ → ↥full → Fin n → ℤ) (proper : κ → σ → ℂ)
    (c : κ → (↥full → Λ) → ℂ) (x : κ → ℤ) (t : ↥full → Λ)
    (U P : ℝ) (hu : 0 ≤ U) (hc : ∀ i, (c i t).re = 0)
    (hx : ∀ i, ‖(x i : ℂ)‖ ≤ U)
    (hg : ∀ i j, ‖gridLabelB full H j (δ i j)‖ ≤ P)
    (hr : ∀ i j, j ∈ fullᶜ → ‖proper i j‖ ≤ P) :
    let z := (∑ i, (x i : ℂ) • (fun y => atomPhase full (gridLabelA full v)
      (gridLabelB full H) (δ i) (proper i) (c i y) y)) t
    ‖Complex.exp z.1‖ ≤ 1 ∧ ∀ j, ‖z.2 j‖ ≤ max 1 ((Fintype.card κ : ℝ) * (U * P)) := by
  intro z
  have h := weighted_atom_size full v H δ proper (fun i => c i t) x t U P hu hc hx hg hr
  have same : ‖Complex.exp z.1‖ = 1 ∧ ∀ j, ‖z.2 j‖ ≤ (Fintype.card κ : ℝ) * (U * P) := by
    simpa only [z, Finset.sum_apply, Pi.smul_apply] using h
  exact ⟨same.1.le, fun j => (same.2 j).trans (le_max_right _ _)⟩

private theorem directionTarget {τ : ℝ} (h : 0 < τ) (loss : ℝ) :
    0 < τ / (2 * (2:ℝ)^loss) :=
  div_pos h (mul_pos zero_lt_two (Real.rpow_pos_of_pos zero_lt_two _))

private theorem directionBudget {z B η t : ℝ} (h : z ≤ B - 2*t) (hη : η ≤ t) :
    z ≤ B - (η+t) :=
  h.trans (sub_le_sub_left ((add_le_add hη (le_refl t)).trans_eq (two_mul t).symm) B)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W Λ₀ W₀ : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [Fintype Λ₀] [DecidableEq Λ₀] [Fintype W₀] [DecidableEq W₀]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

-- N5Precision 在原站点调用此引理。用原方向和移位构造消去 hd、hlocal，
-- 再以两支渐近吸收提供预算及目标 τ。
theorem n5DirectionToSliceTolerance {Shift Y : Type} [Fintype Y]
    (b : (Λ₀ × W₀) ≃ ((↥full → u.Λ) × W))
    (j : Bool → Ξ) (mask : Bool → Finset (Fin k))
    (hj : ∀ a, u.letter (j a) = .inr (mask a))
    (H : ↥full → Fin n₀ → ℂ) (U P M τ loss : ℝ)
    (ha : 0 ≤ u.a₁) (hb : 0 ≤ u.b₁) (hu : 0 ≤ U) (hp : 0 ≤ P)
    (hm : 0 ≤ M) (hτ : 0 < τ)
    (hc : ∀ w r t, (u.scalar w r t).re = 0)
    (hg : ∀ w r l, ‖gridLabelB full H l (u.Δ w r l)‖ ≤ P)
    (hr : ∀ w r i, i ∈ fullᶜ → ‖u.proper w r i‖ ≤ P)
    (hδ : ∀ w r l, (∑ i, ‖(u.Δ w r l i : ℂ)‖) ≤ M)
    (hx : ∀ a i w r, ‖(u.x (j a) (mask a) i w r : ℂ)‖ ≤ U) :
    letI := u.finΛ
    letI := u.decΛ
    let e := reorderEquiv (RetainedBox full m J) (Fin k → Fin N) b
    let v := fun Z w a (t : ↥full → u.Λ) => atomPhase full (gridLabelA full u.v₀) (gridLabelB full Z)
      (u.Δ w a) (u.proper w a) (u.scalar w a (fun l => (u.e (t l)).1)) t
    let z := fun a (p : Λ₀ × W₀ × (Fin k → Fin N)) =>
      let y := b (p.1,p.2.1)
      (∑ r, (u.x (j a) (mask a) p.2.2 y.2 r : ℂ) • v H y.2 r) y.1
    let K := J + full.card * (m-1)
    let t := τ / (2 * (2:ℝ)^loss)
    let L := max 1 ((Fintype.card κ : ℝ) * (U * P))
    let C := (Fintype.card (RetainedBox full m J × (Λ₀ × W₀ × (Fin k → Fin N))) : ℝ)^2 *
      u.a₁ * u.b₁ * K
    let D₁ := (Fintype.card κ : ℝ) * U * M
    let ε := min 1 t / ((1+C * (max 1 ((Fintype.card σ : ℝ)*(L+1)))^K)*(1+D₁))
    let E := M * ε
    let err := (Fintype.card κ : ℝ) * (U * E)
    let η := (Fintype.card (RetainedBox full m J × (Λ₀ × W₀ × (Fin k → Fin N))) : ℝ)^2 *
      u.a₁ * u.b₁ * ((1:ℝ) * K * (max 1 ((Fintype.card σ : ℝ) * (L+err)))^K * err)
    let A := fun a => u.C.submatrix id e *
      Matrix.blockDiagonal (fun p => retainedMatrix full m J (polyMul
        (phaseCoupling K (fun l => Complex.exp (z a p).1 * expWeight l)
          (phaseLinear (z a p).2)))) * u.R.submatrix e id
    0 < ε ∧ ((∀ l i, ‖u.B₀ l i - H l i‖ ≤ ε) →
    η ≤ t ∧
    ∀ (Z : Bool ⊕ Shift → Matrix X X ℂ) (localErr : Shift → Matrix X X ℂ)
      (B₀ R : ℝ) (n T len : ℕ)
      (terms : Fin n × Bool → List (ℂ × List (Bool ⊕ Shift)))
      (corr : Fin n × Bool → Matrix X X ℂ) (out : Matrix Y X ℂ) (input : Matrix X Y ℂ),
    2 ≤ B₀ →
    (∀ l x y, ‖Z l x y‖ ≤ B₀ - 2*t) →
    (∀ l x y, ‖localErr l x y‖ ≤ t) →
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
    Real.sqrt (∑ a, ‖F Z a - F V a‖^2) ≤ τ) := by
  letI := u.finΛ
  letI := u.decΛ
  intro e v z K t L C D₁ ε E err η A
  have ht : 0 < t := directionTarget hτ loss
  have hL : 1 ≤ L := le_max_left _ _
  have prec := directionPrecision
    ((Fintype.card (RetainedBox full m J × (Λ₀ × W₀ × (Fin k → Fin N))) : ℝ)^2 *
      u.a₁ * u.b₁) (Fintype.card κ) U M L t (Fintype.card σ) K
    (mul_nonneg (mul_nonneg (sq_nonneg _) ha) hb) (Nat.cast_nonneg _) hu hm hL ht
  have he : 0 < ε := prec.1
  have hη : η ≤ t := prec.2
  refine ⟨he, fun hd => ⟨hη, ?_⟩⟩
  have hE : 0 ≤ E := mul_nonneg hm he.le
  have grid (w : W) (r : κ) (l : ↥full) :
      ‖gridLabelB full u.B₀ l (u.Δ w r l) - gridLabelB full H l (u.Δ w r l)‖ ≤ E := by
    exact directionGrid (u.Δ w r l) (u.B₀ l) (H l) he.le (hδ w r l) (hd l)
  have size (a : Bool) (p : Λ₀ × W₀ × (Fin k → Fin N)) :
      ‖Complex.exp (z a p).1‖ ≤ 1 ∧ ∀ i, ‖(z a p).2 i‖ ≤ L := by
    let y := b (p.1,p.2.1)
    exact directionAtomSize full u.v₀ H (u.Δ y.2) (u.proper y.2)
      (fun r t => u.scalar y.2 r (fun l => (u.e (t l)).1))
      (u.x (j a) (mask a) p.2.2 y.2) y.1 U P hu (fun r => hc y.2 r (fun l => (u.e (y.1 l)).1))
      (hx a p.2.2 y.2) (hg y.2) (hr y.2)
  intro Z localErr B₀ R n T len terms corr out input hB hZ hlocal hX hn hl hT
    hcard hterms hR hword hw hcorr ho hi hloss V F
  have bound (l x y) : ‖Z l x y‖ ≤ B₀ - (η+t) :=
    directionBudget (hZ l x y) hη
  have res := n5OriginalBasisStationError (Shift := Shift) (Y := Y) (Λ₀ := Λ₀) (W₀ := W₀) u b j mask hj H 1 L E U zero_le_one hL hE hu hx grid
    (fun a p => (size a p).1) (fun a p => (size a p).2)
    Z localErr t B₀ R loss n T len terms corr out input ht.le hB bound hlocal hX hn hl hT
    hcard hterms hR hword hw hcorr ho hi hloss
  exact res.2.2.2.2.trans (directionLoss τ loss η hη)

#print axioms n5DirectionToSliceTolerance
end Q484.Compression
