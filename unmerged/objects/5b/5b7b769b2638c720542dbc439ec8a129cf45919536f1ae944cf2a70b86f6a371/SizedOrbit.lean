import Q484.SignedFull.ActualStationPrice
import Q484.SignedFull.ActualMatrixSizes
import Q484.TraceNext.DimensionOuter
namespace Q484.CompareFull
open Q484.TraceNext
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384


set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

variable {F B₀ Ξ : Type} [Field F] [NumberField F] [Field B₀] [NumberField B₀]
  [Algebra B₀ F] [IsScalarTower ℚ B₀ F]
  (τ : F →ₐ[ℚ] ℂ) (γ : F ≃ₐ[B₀] F) {n₁ r₁ : ℕ}
  (x : ℝ) (digits : Fin (n₁*r₁) × Bool → ℤ → List Ξ)
  (test : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → (Ξ → ℕ) → (Ξ → ℕ) → Prop)

def SizedOrbitInput (c z : ℝ) (k₁ d m : ℕ) (D E : ℝ)
    (target : Option ℝ) (power : ℕ) (K C : ℝ)
    (S : AddSubgroup ((Fin k₁ → Fin d) → ZMod (m^k₁)))
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k₁)))ˣ)
    (direction : (Fin k₁ → Fin d) → ℂ)
    (R : ℕ) (tol : ℝ) : Prop :=

    let R₁ := smoothR m
    let α := Fin k₁
    let a₀ := exponent d k₁
    let n := d^k₁
    let J := ⌈(m:ℝ)*R₁^20⌉₊
    let J₀ := jetOrder m
    let N := m^k₁
    let count := ⌈(X m)^3⌉₊
    let β := Fin count
    let k := k₁*(count*d)
    ∀ {G : Type} [Group G] [Fintype G] [DecidableEq G] [NeZero N] [Nonempty β]
    (s : Ξ → ℤ),
    let P := (m:ℝ)*D^(2*a₀)
    let W₀ := (α × β → JetIndex d J₀)
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    let I₁ := (Fin k → Fin N)
    let Y₁ := Subtype (allowedLabels β (relabelGroup g S : Set ((α → Fin d) → ZMod N)))
    let T₁ := RetainedBox F₁ m J
    let X₀ := Y₁ × ((T₁ × (α × β → G)) × W₀)
    ∀ (letters : Ξ → Matrix X₀ X₀ F),
    let Z := fun l => (letters l).map (orbitEmbedding τ γ)
    ∀ (hindex : (relabelGroup g S).index = m)
    (shift : Ξ → Prop) (reg : Ξ → α × β)
    (M₀ D' : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D' t * M₀ t = 1) (h : (α → Fin d) → ℂ)
    (hem : globalFullTransform M₀ h = direction)
    (hdir : ∀ g, ‖h g‖ ≤ (m:ℝ)^power)
    (hM : ∀ t j l, ‖M₀ t j l‖ ≤ (m:ℝ)^power)
    (hD : ∀ t j l, ‖D' t j l‖ ≤ (m:ℝ)^power)
    (e : Fin k ≃ α × β × Fin d) (B : ℕ) (hB : 1 ≤ B)
    (q' : α × β → G → Fin d → ZMod N) (hq' : ∀ r, Function.Bijective (q' r)),
    ∀ (χ : α × β → G → G →* ℂˣ) (hχ : ∀ r, Function.Injective (χ r))
    (enum : Fin n ≃ (α → Fin d))
    (hside : (B:ℝ) ≤ P*R₁^C)
    (l₀ : Ξ) (hsign : ∀ l, (s l).natAbs ≤ 1)
    {Cell : Type} (cell : α × β → JetIndex d J₀ × G → Cell)
    (mat : Ξ → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ)
    (hdiam : ∀ r p q, cell r p = cell r q → ∀ j,
      (singleFreq (q' r) p j - singleFreq (q' r) q j).natAbs ≤ B)
    (hcell : ∀ l i j, mat l i j ≠ 0 → cell (reg l) i = cell (reg l) j)
    (hmat : ∀ l i j, ‖mat l i j‖ ≤ 2^(P*R₁^C))
    (left : ∀ l, shift l →
      let U := simplexSampleU (RingHom.id ℂ) (χ (reg l)) J₀ (M₀ (reg l).1) (q' (reg l))
      let V := simplexSampleD (RingHom.id ℂ) (χ (reg l)) J₀ (D' (reg l).1) (q' (reg l))
      ∃ Z₀ L E₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      Z l = originalShift T₁ Y₁ (reg l) Z₀ ∧ Z₀ - U * mat l * V = L + E₀ ∧
      2*R^3*L.rank ≤ Fintype.card (JetIndex d J₀ × G) ∧
      ∀ p j, ‖E₀ p j‖ ≤ tol)
    (right : ∀ l, ¬ shift l →
      let E := expandMatrix (fullSelectionIndices α (β × Fin d)) (fullDirectionMatrix β h)
      Z l = globalBlocks (fun x : Y₁ => globalJet F₁ m J J₀
        (fun i j => (s l : ℂ) * E i j) χ (ZMod.stdAddChar (1 : ZMod N) ^ s l) q' x.val)),
    let H₀ := Fintype.card (JetIndex (F₁ᶜ).card J × (((P₁ → ZMod N) × W₀) × I₁))
    let total := n*F₁.card
    let steps := gridS k₁ m
    Fintype.card X₀ = H₀*N^total →
    0 < H₀ → 1 ≤ (F₁.card:ℝ) → total ≤ auxU k₁ m →
    log (H₀:ℝ) ≤ (F₁.card:ℝ) * (passiveBeta k₁ d * log R₁) →
    (Fintype.card ↥(allSelections α (β × Fin d)) : ℝ) ≤ R₁^c →
    (Fintype.card ↥(allSelections α (β × Fin d)) : ℝ) ≤ (2:ℝ)^(R₁^z) →
    (∀ U : Fin k₁ → ℕ, (∀ t, (U t : ℝ) ≤ (m : ℝ) * D^(2*a₀) * R₁^C) →
        ((∏ t, U t : ℕ) : ℝ) ≤ (2:ℝ)^(R₁^z) ∧ (N : ℝ) ≤ (2:ℝ)^(R₁^z)) →
    orbitGoal τ γ x digits test X₀ letters H₀ total N steps


theorem sizedOrbit {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k₁ d : ℕ} (hk : 2 ≤ k₁) (hd : 0 < d) (K C c z : ℝ) (hc : 0 < c) (hz : 1 ≤ z) :
    ∀ᶠ i in atTop,
    let m := seq i
    let D := (deg i : ℝ)
    let R := ⌈2*smoothR m⌉₊
    ∀ {E : ℝ} {target : Option ℝ} {power : ℕ}
    {S : AddSubgroup ((Fin k₁ → Fin d) → ZMod (m^k₁))}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k₁)))ˣ}
    {direction : (Fin k₁ → Fin d) → ℂ}
    {I : Type} [Fintype I] [DecidableEq I] {letters₀ : Ξ → Matrix I I F}
    {H b N₀ s₀ : ℕ},
    LocalizedLetters D E target power K C S g direction (orbitEmbedding τ γ).toRingHom I letters₀ H b N₀ s₀ →
    ∀ tol : ℝ,
    (2:ℝ)^(-((m:ℝ)*D^(2*exponent d k₁)*(smoothR m)^(target.elim 2 (fun t => max (E+3) t + 4)))) ≤ tol →
    SizedOrbitInput τ γ x digits test c z k₁ d m D E target power K C S g direction R tol →
    orbitGoal τ γ x digits test I letters₀ H b N₀ s₀ := by
  filter_upwards [outer_dimensions scale hk hd, stationRankBudget scale.m_top K,
    actualMatrixSizes scale k₁ d (exponent d k₁) C c z hc hz] with i dim rank sizes
  intro m D R E target power S g direction I _ _ letters₀ H b N₀ s₀ hlocal tol ht build
  refine LocalizedLetters.orbit τ γ x digits test hlocal R tol (smoothR_pos m) rank ht ?_
  unfold NormalizedOrbitInput
  intro R₁ α a₀ n J J₀ N count β k G _ _ _ _ _ s P W₀ P₁ F₁ I₁ Y₁ T₁ X₀
    letters Z hindex shift reg M₀ D' hDM h hem hdir hM hD e B hB
    q' hq χ hχ enum hside l₀ hsign Cell cell mat hdiam hcell hmat left right H₀ total steps
  have hdim := dim (relabelGroup g S) q' hindex hq
  exact build s letters hindex shift reg M₀ D' hDM h hem hdir hM hD e B hB
    q' hq χ hχ enum hside l₀ hsign cell mat hdiam hcell hmat left right
    hdim.2.2.2.2.2 hdim.1 hdim.2.2.1 hdim.2.2.2.1 hdim.2.2.2.2.1 sizes.1 sizes.2.1 sizes.2.2

#print axioms sizedOrbit
end Q484.CompareFull

