import N5ActualAlphabetTransport
import N5TwoBoxCouplings
import Q484.Corners.BoxExact
import Q484.Tensor.Rank

noncomputable section
namespace Q484.Tensor
open Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical Kronecker
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

private theorem n5ClassicalBlock {X W R L V : Type} [Fintype X] [Fintype W] [Fintype R] {N : ℕ}
    (T : V → Matrix X X ℂ) (f : L → (R → Fin N) → W → V)
    (l : Bool → L) (b : Bool) :
    Matrix.blockDiagonal (fun p : W × (R → Fin N) => T (f (l b) p.2 p.1)) =
      n5InnerBoxLetter T f l b :=
  (box_active (Equiv.refl (X × W × (R → Fin N))) T f (l b)).symm

private theorem n5AdjacentLoss {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (V : Matrix X Y ℂ) (A : Matrix Y X ℂ) (hAV : A * V = 1)
    (M : Bool → Matrix Y Y ℂ) (U : Bool → Matrix X X ℂ) (R : ℕ)
    (loss : ∀ b, R ^ 18 * (V * M b * A - U b).rank ≤ Fintype.card X) :
    R ^ 18 * (V * M false * M true * A - U false * U true).rank ≤ 2 * Fintype.card X := by
  let Z := fun b => V * M b * A
  have eq : Z false * Z true = V * M false * M true * A := by
    unfold Z
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (V * M false) A V,
      hAV, Matrix.mul_one]
  have split : Z false * Z true - U false * U true =
      (Z false - U false) * Z true + U false * (Z true - U true) := by
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [← eq, split, two_mul]
  refine (Nat.mul_le_mul_left _ (rankSumBound _ _)).trans ?_
  rw [Nat.mul_add]
  exact Nat.add_le_add
    ((Nat.mul_le_mul_left _ (Matrix.rank_mul_le_left _ _)).trans (loss false))
    ((Nat.mul_le_mul_left _ (Matrix.rank_mul_le_right _ _)).trans (loss true))

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

def N5InstalledPair (j : Bool → Ξ) (mask : Bool → Finset (Fin k)) : Prop :=
    letI := u.finΛ
    letI := u.decΛ
    let Y := RetainedBox full m J × (↥full → u.Λ)
    let a := Equiv.prodAssoc Y W (Fin k → Fin N)
    let v := fun w b (t : ↥full → u.Λ) => atomPhase full (gridLabelA full u.v₀)
      (gridLabelB full u.B₀) (u.Δ w b) (u.proper w b)
      (u.scalar w b (fun r => (u.e (t r)).1)) t
    let phase := fun l s i w => ∑ b, (u.x l s i w b : ℂ) • v w b
    let Z := fun b => n5InnerBoxLetter (labelAction full m J) (phase (j b)) mask b
    let re := fun b => (u.R * u.U₀ (j b) * u.C).submatrix a.symm a.symm
    (∀ b, re b = Z b) ∧
    re false * re true = Z false * Z true ∧
    u.C * (Z false * Z true).submatrix a a * u.R = u.U₀ (j false) * u.U₀ (j true)

theorem n5InstalledPair (j : Bool → Ξ) (mask : Bool → Finset (Fin k))
    (letter : ∀ b, u.letter (j b) = .inr (mask b)) :
    N5InstalledPair u j mask := by
  letI := u.finΛ
  letI := u.decΛ
  unfold N5InstalledPair
  intro Y a v phase Z re
  obtain ⟨_,active,each,_,back⟩ := n5ActualAlphabetTransport u
  have read (b : Bool) : re b = Z b := by
    refine (active (j b) (mask b) (letter b)).trans ?_
    refine Eq.trans ?_ (n5ClassicalBlock (labelAction full m J) (phase (j b)) mask b)
    apply Matrix.ext
    rintro ⟨x,p⟩ ⟨y,q⟩
    by_cases h : p = q
    · subst q
      simp [Matrix.blockDiagonal_apply, phase, v]
    · simp [Matrix.blockDiagonal_apply, h]
  refine ⟨read,by rw [read,read],?_⟩
  have h := back (j false) (j true)
  rw [← each (j false), ← each (j true)] at h
  rw [← read false, ← read true]
  exact h
end
end Q484.Tensor

namespace Q484.Tensor
open Q484.Corners Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option quotPrecheck false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {α β γ W Ξ X D : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype D] [DecidableEq D]
    {N n₀ k m J d₀ : ℕ} [NeZero N] {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]

local notation "S₁" => (allSelections α (β × γ))
local notation "P₁" => ↥((fullSelectionIndices α (β × γ))ᶜ)
local notation "F₁" => (collapsedFull P₁ (α → β))
local notation "E₁" => (collapsedEquiv P₁ (α → β))
local notation "G₁" => (α × (β × γ))

variable (u : BoxInputs Ξ X D ↥(allSelections α (β × γ)) ((↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N) × W) k m J d₀ N (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) q)
    (A₀ : Matrix (α → γ) (Fin n₀) ℤ) (res : D → (α → γ) → ZMod N) (s : Ξ → ℤ)
    (d : Ξ → W × (Fin k → Fin N) → (α × (β × γ)) → ℤ)

variable (Λ : Set ((α → γ) → ZMod N)) (label : u.Λ ≃ ↥Λ)
local notation "I₁" => (Fin k → Fin N)
local notation "Y₁" => (Subtype (allowedLabels β Λ))
local notation "T₁" => (RetainedBox F₁ m J)
local notation "Ω₁" => (T₁ × Y₁ × W × I₁)


/-- Conditional bridge to Q484Recovery087. At the adjacent active-letter
installation before N5Stations, call n5InstalledAdjacentCouplings on the
same u, A₀, res, s, d, Λ, label, D₀, origin, mat, h, R, V and A.
Discharge the installation equations and bounds with that box, and replace
j, mask and letter by the two consecutive original indices, masks and
their alphabet equations. Remove these external parameters at that call
and recheck. No equality of the ideal and installed matrices is required. -/
theorem n5InstalledAdjacentCouplings
    (D₀ : Matrix (Fin n₀) (α → γ) ℤ) (hv : u.v₀ = fun _ t => ColumnMap N D₀ (label t).val)
    (hres : ∀ t, (label t).val - ColumnMap N A₀ (ColumnMap N D₀ (label t).val) = res (u.e t).1)
    (origin : W × I₁ → G₁ → ℤ) (mat : Ξ → Matrix (W × I₁) (W × I₁) ℂ)
    (hsupp : ∀ l i j, mat l i j ≠ 0 → origin i = origin j) (h : Fin n₀ → ℂ)
    (hu : ∀ j, u.B₀ j = h) (R : ℕ) (hJ : 0 < J) (hd : 0 < (F₁ᶜ).card)
    (budget : R ^ 18 * ((F₁ᶜ).card * (Fintype.card β ^ Fintype.card α * m)) ≤ J)
    {U H : ℝ} (hU : 1 ≤ U) (hρ : ∀ i x, ‖(origin i x : ℂ)‖ ≤ U)
    (hh : ∀ g, ‖∑ i, (A₀ g i : ℂ) * h i‖ ≤ H)
    (V : Matrix X Ω₁ ℂ) (A : Matrix Ω₁ X ℂ) (hAV : A * V = 1) (hVA : V * A = 1)
    {v a : ℝ} (hV : ∀ i j, ‖V i j‖ ≤ v) (hA : ∀ i j, ‖A i j‖ ≤ a)
    (j : Bool → Ξ) (mask : Bool → Finset (Fin k))
    (letter : ∀ b, u.letter (j b) = .inr (mask b)) :
    let b := matchingEquiv β Λ label W
    let E := expandMatrix (fullSelectionIndices α (β × γ))
      (fullDirectionMatrix β (fun g => ∑ i, (A₀ g i : ℂ) * h i))
    let ρ := fun (p : W × I₁) j => (origin p j : ℂ)
    let r := fun (p : W × I₁) j => (origin p j : ZMod N)
    let K := J + (F₁).card * (m-1)
    let bound := cornerEntryBound α β γ m J U H
    ∃ (C D' : Matrix Ω₁ Ω₁ ℂ) (cd : C * D' = 1) (dc : D' * C = 1)
      (cl : ∀ i j, ‖C i j‖ ≤ bound) (dl : ∀ i j, ‖D' i j‖ ≤ bound),
    let t := installBoxBasis u b V A C D' hAV hVA dc cd hV hA cl dl
    let w := installBoxLattice t A₀ res s d
    let M := fun b : Bool =>
      let Δ := fun i j' => (d (j b) i j' : ℂ)
      let δ := fun i j' => (d (j b) i j' : ZMod N)
      let χ := fun (_ : W × I₁) (x : ZMod N) (n : ℕ) =>
        ZMod.stdAddChar x ^ (s (j b)) * expWeight n * (s (j b) : ℂ)^n
      Matrix.blockDiagonal (fun i : Y₁ × W × I₁ => retainedMatrix F₁ m J (polyMul
        (phaseCoupling K (scalarWeights S₁ (allowedLabels β Λ) χ (r + δ) i)
          (phase S₁ (rowForm E) ((ρ + Δ) i.2)))))
    N5InstalledPair w j mask ∧
    (∀ b, R ^ 18 * (V * M b * A - w.U₀ (j b)).rank ≤ Fintype.card X) ∧
    R ^ 18 * (V * M false * M true * A - w.U₀ (j false) * w.U₀ (j true)).rank ≤
      2 * Fintype.card X := by
  intro b E ρ r K bound
  obtain ⟨C,D',cd,dc,cl,dl,_,active⟩ :=
    box_exact u A₀ res s d Λ label D₀ hv hres origin mat hsupp h hu R hJ hd budget
      hU hρ hh V A hAV hVA hV hA
  refine ⟨C,D',cd,dc,cl,dl,?_⟩
  intro t w M
  have single (a : Bool) : R ^ 18 * (V * M a * A - w.U₀ (j a)).rank ≤ Fintype.card X :=
    active (j a) (mask a) (letter a)
  exact ⟨n5InstalledPair w j mask (fun a => letter a), single,
    n5AdjacentLoss V A hAV M (fun a => w.U₀ (j a)) R single⟩

#print axioms n5InstalledPair
#print axioms n5InstalledAdjacentCouplings
end Q484.Tensor
end
