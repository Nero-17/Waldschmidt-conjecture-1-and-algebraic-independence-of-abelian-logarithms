import Q484.JointCrystal.ManyNodePhysical
import Q484.JointCrystal.ManyNodeConjugate
noncomputable section
namespace Q484.JointCrystal
open Q484.Compression Q484.Smooth Q484.Tensor
open scoped Kronecker Classical

variable {σ Λ D A₀ E W : Type*} [Fintype σ] [DecidableEq σ] [Fintype A₀]
    [Fintype Λ] [DecidableEq Λ] [Fintype D] [DecidableEq D]
    [AddCommGroup E] [Module ℂ E] {k : ℕ} [Fintype W] [DecidableEq W]
    {d₁ : ℕ} {N n : ℕ} [NeZero N] [NeZero n]
    (H : AddSubgroup (Fin d₁ → ZMod N)) [Fintype H]

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

theorem manyNodeConjugatePhysical {Y : Type*} [Fintype Y] [DecidableEq Y] {d₀ : ℕ} (full : Finset σ) (m J : ℕ) (e : Λ ≃ D × H)
    (p₀ : (↥full → D) × (W × (Fin k → Fin n)))
    (j₀ : ↥full)
    (l : W → A₀ → Fin k → (E →ₗ[ℂ] ℂ)) (b₀ g : W → Fin k → E)
    (G B : W → A₀ → Fin k → ℤ)
    (hg : ∀ w a j, l w a j (g w j) = (G w a j : ℂ))
    (hb₀ : ∀ w a j, l w a j (b₀ w j) = (B w a j : ℂ))
    {K : Type} [Field K] (M₁ : Matrix (Fin d₁) (Fin d₁) (ZMod N)) (hM : IsUnit M₁)
    (κ : (ZMod N)ˣ) (ρ : K →+* ℂ) (ζ : K) (hζ : ρ ζ = ZMod.stdAddChar κ.val)
    (χ₀ : Multiplicative (Fin d₁ → ZMod N) → Multiplicative (Fin d₁ → ZMod N) →* Kˣ)
    (hformula : ∀ x y, (χ₀ x y : K) = ζ ^ (∑ i, x.toAdd i * y.toAdd i).val)
    (proper : W → A₀ → σ → ℂ) (scalar : W → A₀ → (↥full → D) → ℂ)
    (Δ : W → A₀ → ↥full → Fin d₁ → ℤ) (z : ↥full → ((Fin d₁ → ℤ) →+ ℂ))
    (q : Fin d₁ → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)]
    (hsize : Nat.card (Fin d₁ → ZMod N) = N ^ Fintype.card (Fin d₁))
    (hm : m * Nat.card H = d₀ * N ^ Fintype.card (Fin d₁))
    (base : ↥full → Fin (tileRows d₀ (∏ i, q i)) → Fin d₁ → ℤ)
    (L₀ ε : ℝ) (hL : 1 ≤ L₀) (hε : 0 < ε)
    (hbnd : ∀ j, ∀ φ : AddChar H ℂ, ∀ k : Fin m,
      ‖z j (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base j r i)
        (tileGrouping H q hq (finDualGrid (Fin d₁) N) hsize hm (φ,k)).val)‖ ≤ L₀)
    (hgap : ∀ j, ∀ φ : AddChar H ℂ, ∀ a b : Fin m, a ≠ b →
      ε ≤ ‖z j (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base j r i)
        (tileGrouping H q hq (finDualGrid (Fin d₁) N) hsize hm (φ,b)).val) -
        z j (frequency (fun i => N * q i) (fun r i => (N : ℤ) * base j r i)
        (tileGrouping H q hq (finDualGrid (Fin d₁) N) hsize hm (φ,a)).val)‖)
    (C : Matrix Y (((RetainedBox full m J × (↥full → Λ)) × W) × (Fin k → Fin n)) ℂ)
    (R : Matrix (((RetainedBox full m J × (↥full → Λ)) × W) × (Fin k → Fin n)) Y ℂ)
    (hrc : R * C = 1) (hcr : C * R = 1)
    (a₁ b₁ : ℝ) (hc : ∀ x y, ‖C x y‖ ≤ a₁) (hr : ∀ x y, ‖R x y‖ ≤ b₁) :
    let atChar := fun (u : Fin d₁ → ℤ) (x : H) =>
      ρ (Q484.Smooth.globalShiftChar χ₀ (curveBoxDual M₁ hM κ) (curveBoxDual_bijective M₁ hM κ)
        (fun i => (u i : ZMod N))
        (Multiplicative.ofAdd ((curveBoxTransport M₁ hM).symm x.val)) : K)
    let b := fun w a => atomLinear full z (Δ w a) (proper w a)
    let d := fun w a t => Complex.exp (scalar w a t)
    let v := fun w a (t : ↥full → Λ) =>
      (scalar w a (fun j => (e (t j)).1) +
        ∑ j, Complex.log (atChar (Δ w a j) (e (t j)).2), b w a)
    let x := signedFrequency (N := n) G B
    let r := fun l (k : W × (Fin k → Fin n)) i => ∑ a, (x l k.2 k.1 a : ℂ) * b k.1 a i
    let c := fun l (k : W × (Fin k → Fin n)) p => absorbPhase j₀
      (∏ a, d k.1 a p ^ x l k.2 k.1 a) (fun _ => 1)
    let δ := fun l (k : W × (Fin k → Fin n)) j => ∑ a, x l k.2 k.1 a • Δ k.1 a j
    let η := (↥full → D) × (W × (Fin k → Fin n))
    let X := RetainedBox full m J × (↥full → Λ)
    let a := (Equiv.prodAssoc X W (Fin k → Fin n)).trans (labelEquiv H full m J e (W × (Fin k → Fin n)))
    let A := selectionAlphabet n Finset.univ (physicalCoefficient l v b₀ g) (spectatorAction W (labelAction full m J))
    let Z := fun b : Fin k → ℤ => (1 : Matrix (JetIndex (fullᶜ).card J) (JetIndex (fullᶜ).card J) ℂ) ⊗ₖ
      ((1 : Matrix (↥full → D) (↥full → D) ℂ) ⊗ₖ blockShiftLetter n W b)
    let Q := fun l (p : η) => markedBlock (properTaylor full J
      (phaseCoupling (J + full.card*(m-1)) expWeight
        (∑ i ∈ fullᶜ, MvPolynomial.C (phaseCoordinates (identitySelections σ) (identityMatrix σ) (r l p.2) i) * MvPolynomial.X i))) p
    let shifts := Sum.elim (fun _ : Fin k → ℤ => fun _ : η => fun _ : ↥full => (0 : Fin d₁ → ℤ))
      (fun l (p : η) => δ l p.2)
    let weights := Sum.elim (fun _ : Fin k → ℤ => fun _ : η => fun _ : ↥full => (1 : ℂ))
      (fun l (p : η) => c l p.2 p.1)
    let indices := Sum.elim (fun _ : Fin k → ℤ => ({p₀} : Finset η)) (fun _ : Finset (Fin k) => Finset.univ)
    let passive := Sum.elim (fun b => fun _ : η => Z b) Q
    let I := Fin (tileRows d₀ (∏ i, q i))
    let F := AddChar (faceBox (fun i => N * q i)) ℂ
    let wave := fun l p j (φ : F) =>
      weights l p j * φ (-(signedFaceShift (fun i => N * q i) (shifts l p j)))
    let boundary := fun l p j =>
      (paddedExceptions (fun i => N * q i) (shifts l p j) (tileRows d₀ (∏ i, q i))).card
    let cost := fun l => ∑ p ∈ indices l, (∑ j, boundary l p j *
      ∏ _j ∈ Finset.univ.erase j, Fintype.card (I × F)) * (passive l p).rank
    let M := fun l (φ : ↥full → F) => ∑ p ∈ indices l, (∏ j, wave l p j (φ j)) • passive l p
    let Y' := (((JetIndex (fullᶜ).card J × η) × (↥full → F)) × (↥full → I))
    ∃ i : Matrix Y' Y ℂ, ∃ p : Matrix Y Y' ℂ, p * i = 1 ∧
      (∀ x y, ‖i x y‖ ≤ (Fintype.card ((↥full → H × Fin m) × (JetIndex (fullᶜ).card J × η)) : ℝ) *
        ((∏ _j : ↥full, (Fintype.card (AddChar H ℂ × Fin m) : ℝ) *
        (1 * (((L₀+1)^(m-1) * (ε^(m-1))⁻¹) * (m.factorial : ℝ)))) * b₁)) ∧
      (∀ x y, ‖p x y‖ ≤ (Fintype.card ((↥full → H × Fin m) × (JetIndex (fullᶜ).card J × η)) : ℝ) *
        (a₁ * ∏ _j : ↥full, (Fintype.card (AddChar H ℂ × Fin m) : ℝ) * (L₀ ^ m * 1))) ∧
      ∀ w : List ((Fin k → ℤ) ⊕ Finset (Fin k)), (i * (w.map fun l => C * A l * R).prod * p -
        repeatedBlock (↥full → I) (Matrix.blockDiagonal
          (fun φ => (w.map fun l => M l φ).prod))).rank ≤
        (if w.isEmpty then Fintype.card Y' - Fintype.card Y else 0) + (w.map cost).sum := by
  intro atChar b d v
  have ha (u : Fin d₁ → ℤ) (x : H) : atChar u x = gridLabel H u x := by
    let t := Multiplicative.ofAdd ((curveBoxTransport M₁ hM).symm x.val)
    have ht : curveBoxTransport M₁ hM t.toAdd = x.val := (curveBoxTransport M₁ hM).apply_symm_apply _
    exact (manyNodeConjugate M₁ hM κ ρ ζ hζ χ₀ hformula u t H (ht.symm ▸ x.property)).trans
      (congrArg (gridLabel H u) (Subtype.ext ht))
  apply manyNodePhysical H full m J e p₀ j₀ l b₀ g G B hg hb₀ v b d Δ z
    (fun _ _ _ => rfl) _ _ q hq hsize hm base L₀ ε hL hε hbnd hgap C R hrc hcr a₁ b₁ hc hr
  · intro w a t
    simp only [v,d,ha,Complex.exp_add,Complex.exp_sum]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    apply Complex.exp_log
    let χ := gridLabel H (Δ w a j)
    let u := (e (t j)).2
    change χ u ≠ 0
    intro hu
    have h : χ u * χ (-u) = 1 := by rw [← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]
    rw [hu,zero_mul] at h
    exact zero_ne_one h
  · intro w a j
    simp [b,atomLinear,j.property]

end Q484.JointCrystal

