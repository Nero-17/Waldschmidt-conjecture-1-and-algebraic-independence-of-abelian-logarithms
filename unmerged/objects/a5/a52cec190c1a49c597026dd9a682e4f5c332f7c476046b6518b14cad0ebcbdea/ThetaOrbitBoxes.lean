import Q484.SignedFull.OrbitAllBoxes
import Q484.TraceNext.ThetaBoxes
noncomputable section
namespace Q484.TraceNext
open Q484.Upper
variable {Pwide : ℝ}
open Q484.Corners
open Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {α β Ξ D : Type} {d J₀ : ℕ} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [DecidableEq (α → β)]
    [Fintype D] [DecidableEq D]
    {N n₀ k m J d₀ : ℕ} [NeZero N] {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]

local notation "W₀" => (α × β → JetIndex d J₀)
local notation "S₁" => (allSelections α (β × (Fin d)))
local notation "P₁" => ↥((fullSelectionIndices α (β × (Fin d)))ᶜ)
local notation "F₁" => (collapsedFull P₁ (α → β))

local notation "G₁" => (α × (β × (Fin d)))

variable (S : AddSubgroup ((α → (Fin d)) → ZMod N))
    (A₀ : Matrix (α → (Fin d)) (Fin n₀) ℤ) (s : Ξ → ℤ)
local notation "Λ" => (S : Set ((α → (Fin d)) → ZMod N))
local notation "I₁" => (Fin k → Fin N)
local notation "Y₁" => (Subtype (allowedLabels β Λ))
local notation "T₁" => (RetainedBox F₁ m J)
local notation "Ω₁" => (T₁ × Y₁ × W₀ × I₁)

open Q484.Tensor Q484.Scales

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
local notation "I₂" => (α × β → JetIndex d J₀ × G)
local notation "Ω₂" => (T₁ × Y₁ × I₂)

local notation "X₀" => (Y₁ × ((T₁ × (α × β → G)) × W₀))

open Q484.MovingCompare Q484.Signed Q484.Quant Q484.Spectral
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  [Algebra F K] [IsScalarTower ℚ F K]

theorem thetaOrbitBoxes (τ : K →ₐ[ℚ] ℂ) (γ : K ≃ₐ[F] K)
    (Z : Ξ → Matrix X₀ X₀ K)
    (D₀ : Matrix (Fin n₀) (α → (Fin d)) ℤ) {b : ℕ}
    (hsplit : Function.LeftInverse (ColumnMap N D₀) (ColumnMap N A₀))
    (hindex : S.index = m) (hfreq : FrequencyBudget S (ColumnMap N A₀).range b)

    (cosets : (S ⧸ ((S ⊓ (ColumnMap N A₀).range).comap S.subtype)) ≃ D)
    (hq₀ : ∀ i, 0 < q i)
    (a₁ : Fin n₀) (u : ↥F₁ → Fin n₀ → ℂ) (M : ℕ)
    (hw : ∀ i, (if i = a₁ then tileRows (S ⊔ (ColumnMap N A₀).range).index (∏ j, q j) else 1) * (N * q i) ≤ M)
    (ε : ℝ) (hε : 0 < ε) (L : ℝ) (hL : 1 ≤ L)
    (hlimit : ∀ j, ∀ x ∈ gridFrequencySet N (S ⊔ (ColumnMap N A₀).range).index q a₁,
      ‖gridLabelB F₁ u j x‖ + ((gridFrequencySet N (S ⊔ (ColumnMap N A₀).range).index q a₁).card : ℝ)^2 *
        (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin n₀) * ∑ i, ‖(x i : ℂ)‖ ≤ L)
    (p₀ : (↥F₁ → D) × (((P₁ → ZMod N) × W₀) × (Fin k → Fin N))) (j₀ : ↥F₁)
    (letter : Ξ → Matrix (((P₁ → ZMod N) × W₀) × I₁) (((P₁ → ZMod N) × W₀) × I₁) ℂ ⊕ Finset (Fin k))
    (hu : ∀ j, u j = u j₀)
    (M₀ D' : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D' t * M₀ t = 1) (h : (α → Fin d) → ℂ) (H δ : ℝ)
    (hcost : ∀ g, ‖globalFullTransform M₀ h g - ∑ i, (A₀ g i : ℂ) * u j₀ i‖ +
      ((gridFrequencySet N (S ⊔ (ColumnMap N A₀).range).index q a₁).card : ℝ)^2 *
        (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin n₀) * ∑ i, ‖(A₀ g i : ℂ)‖ ≤ δ)
    (htarget : ∀ g, ‖globalFullTransform M₀ h g‖ + δ ≤ H)
    (hδ : 0 ≤ δ)
    {R₀ z : ℝ} (e : Fin k ≃ α × β × Fin d) (hJ₀ : 0 < J₀) (B : ℕ) (hB : 1 ≤ B)
    (hP : ((N:ℝ)*J₀)^Fintype.card α ≤ (2:ℝ)^(R₀^z))
    (R : ℕ) (hR : 2 ≤ R) (hJ : 0 < J) (hd : 0 < (F₁ᶜ).card)
    (budget : R ^ 18 * ((F₁ᶜ).card * (Fintype.card β ^ Fintype.card α * m)) ≤ J)
    (qG : α × β → G → Fin d → ZMod N) (hqG : ∀ r, Function.Bijective (qG r))
    (χ : α × β → G → G →* ℂˣ) (hχ : ∀ r, Function.Injective (χ r))
    (hdim : 0 < d)
    (hsize : 4*R^3*Fintype.card (α × β)*d*(J+(F₁).card*(m-1)) ≤ J₀)
    {b₁ H₁ v a : ℝ} (hb₁ : 1 ≤ b₁) (hM : ∀ t i j, ‖M₀ t i j‖ ≤ b₁)
    (hD : ∀ t i j, ‖D' t i j‖ ≤ b₁) (hH₁ : 0 ≤ H₁)
    (hr₁ : 1 + d * (b₁ * (N + (N : ℝ) * J₀)) ≤ Real.exp H₁)
    (hv₁ : (Fintype.card Ω₂:ℝ) *
      (Real.exp (J₀ * H₁) ^ Fintype.card (α × β) * globalProperEntryBound α β d m J b₁) ≤ v)
    (ha₁ : (Fintype.card Ω₂:ℝ) *
      (globalProperEntryBound α β d m J b₁ * simplexLoss d J₀ b₁ ^ Fintype.card (α × β)) ≤ a)
    (hR₀ : 12 ≤ R₀) (hz : 0 ≤ z) (hv₀ : 0 ≤ v) (hb : 0 ≤ (cornerEntryBound α β (Fin d) m J ((N:ℝ)*J₀) H)) (ha : 0 ≤ a)
    (hX : (Fintype.card X₀ : ℝ) ≤ 2^((m:ℝ)*R₀^z))
    (uv : v ≤ 2^((m:ℝ)*R₀^z)) (ub : (cornerEntryBound α β (Fin d) m J ((N:ℝ)*J₀) H) ≤ 2^((m:ℝ)*R₀^z)) (ua : a ≤ 2^((m:ℝ)*R₀^z))
    (hs : (Fintype.card (P₁ ⊕ (α → β)) : ℝ) ≤ 2^(R₀^z))
    (hκ : (Fintype.card ↥S₁ : ℝ) ≤ 2^(R₀^z))
    (hH : 1 ≤ H) (hH' : H ≤ 2^(R₀^z))
    (hj : (J:ℝ) ≤ m*R₀^z) (hf : ((F₁).card:ℝ) ≤ R₀^z)

    (hB' : ((B^Fintype.card α:ℕ):ℝ) ≤ 2^(R₀^z))
    {n k₁ D₁ : ℕ} (enum : Fin n ≃ (α → (Fin d))) (hα : Fintype.card α = k₁)
    (a₀ C₁ η z₁ : ℝ) (hq : q = sideMultiplier (fun j => ‖fun t => A₀ (enum t) j‖) D₁ (2*a₀*k₁) η)
    (hside : (B:ℝ) ≤ (m:ℝ)*(D₁:ℝ)^(2*a₀)*R₀^C₁)
    (hm : 4 ≤ m) (hpoly : (m:ℝ)*R₀^z ≤ ((m^3:ℕ):ℝ))
    (hl : L ≤ 2^(m^4)) (he : (2:ℝ)^(-(m:ℝ)^4)/3 ≤ ε)
    (l₀ : Ξ) (hsign : ∀ l, (s l).natAbs ≤ 1)
    (hr : R₀ ≤ R) (ht : 12 ≤ R₀^z)
    (tol : ℝ) (htol : 0 ≤ tol) (hscale : (2:ℝ)^((m:ℝ)*R₀^(2*z+2)) * δ ≤
      tol)
    {Cell : Type} (cell : W₀ × I₁ → Cell)
    (mat : Ξ → Matrix (W₀ × I₁) (W₀ × I₁) ℂ)
    (hdiam : ∀ p q, cell p = cell q → ∀ j,
      (jetFrequency e p j - jetFrequency e q j).natAbs ≤ B)
    (hcell : ∀ l i j, mat l i j ≠ 0 → cell i = cell j)
    (hmat : (m:ℝ) ≤ Pwide ∧ ∀ l i j, ‖mat l i j‖ ≤ 2^(Pwide*R₀^z))
    (hletter : ∀ l f, letter l = Sum.inl f → f = boxRegister (P₁ → ZMod N) (mat l))
    (left :
      let U := globalBlocksC Y₁ (multiJointC T₁ (fun r : α × β =>
        simplexSampleU (RingHom.id ℂ) (χ r) J₀ (M₀ r.1) (qG r)))
      let V₀ := globalBlocksD Y₁ (multiJointD T₁ (fun r : α × β =>
        simplexSampleD (RingHom.id ℂ) (χ r) J₀ (D' r.1) (qG r)))
      ∀ l f, letter l = Sum.inl f →
      let g := (jetBoxEquiv qG hqG e J₀).symm
      ∃ L E₀ : Matrix X₀ X₀ ℂ, (Z l).map (orbitEmbedding τ γ) - U * registerShift T₁
        (registerShift Y₁ ((mat l).submatrix g g)) * V₀ = L + E₀ ∧
      2 * R^3 * L.rank ≤ Fintype.card X₀ ∧ ∀ i j, ‖E₀ i j‖ ≤ tol)
    (hd₀ : 0 < (S ⊔ (ColumnMap N A₀).range).index)
    (right : ∀ l mask, letter l = Sum.inr mask →
      let E := expandMatrix (fullSelectionIndices α (β × Fin d)) (fullDirectionMatrix β h)
      (Z l).map (orbitEmbedding τ γ) = globalBlocks (fun x : Y₁ => globalJet F₁ m J J₀
        (fun i j => (s l : ℂ) * E i j) χ (ZMod.stdAddChar (1 : ZMod N) ^ s l) qG x.val)) :
    ∃ (q₀ : Fin n₀ → ℕ) (hq₀ : ∀ i, NeZero (N * q₀ i)),
    letI := hq₀
    ∃ (w : BoxInputs Ξ X₀ D ↥S₁ ((P₁ → ZMod N) × W₀) k m J (S ⊔ (ColumnMap N A₀).range).index N F₁ q₀) (err : ℕ),
    ∃ (lengths : Fin k₁ → ℕ) (widths : ↥F₁ → Fin n₀ → ℕ) (P : ℝ),
    q₀ = sideMultiplier (fun j => ‖fun t => A₀ (enum t) j‖) D₁ (2*a₀*k₁) η ∧
    (∀ l mask i p g, (w.x l mask i p g).natAbs ≤ ∏ t, lengths t) ∧
    (∀ p g j i, (w.Δ p g j i).natAbs ≤ widths j i) ∧
    (∀ t, (lengths t:ℝ) ≤ (m:ℝ)*(D₁:ℝ)^(2*a₀)*R₀^C₁) ∧
    (∀ j i, (widths j i:ℝ) ≤ ‖fun t => A₀ (enum t) i‖) ∧
    0 ≤ P ∧ (∀ p g j, j ∈ F₁ᶜ → ‖w.proper p g j‖ ≤ P) ∧
    (∀ p g x, (w.scalar p g x).re = 0) ∧
    P ≤ (2:ℝ)^(R₀^z₁) ∧
    w.L₀ ≤ 2^(m^4) ∧ (2:ℝ)^(-(m:ℝ)^4)/3 ≤ w.ε ∧
    w.a₁ ≤ 2^(m^4) ∧ w.b₁ ≤ 2^(m^4) ∧
    (err:ℝ)*R₀^3 ≤ Fintype.card X₀ ∧
    (∀ l T, w.letter l = Sum.inl T → ∀ i j, ‖T i j‖ ≤ 2^(Pwide*R₀^z)) ∧
    ∀ (n' s' : ℕ) (x : ℝ) (digits : Fin (n'*s') × Bool → ℤ → List Ξ) (C : ℝ),
      (∀ l b i j, ‖w.M l b i j‖ ≤ C) →
      let A := (↥F₁ → AddChar (faceBox (fun i => N*q₀ i)) ℂ) × (↥F₁ → D)
      let I := ↥F₁ → Fin (tileRows (S ⊔ (ColumnMap N A₀).range).index (∏ i, q₀ i))
      let H₂ := JetIndex (F₁ᶜ).card J × (((P₁ → ZMod N) × W₀) × (Fin k → Fin N))
      ∃ v : OrbitLetters τ γ x Z digits, Fintype.card v.A = Fintype.card A ∧
        Fintype.card v.I = Fintype.card I ∧ Fintype.card v.H = Fintype.card H₂ ∧
        v.U = max 0 w.bound ∧ v.V = max 0 w.bound ∧
        v.digitSize = max 1 ((2:ℝ)^(Pwide*R₀^(2*(z+1)+1)))+(tol+tol) ∧
        v.digitError = tol+tol ∧ v.matrixSize = C ∧
        (∀ a, (v.error a).rank ≤ err) ∧ (∀ a, v.cost a = w.cost a) := by
  obtain ⟨q',hq',w,err,lens,widths,P,heq,hx,hΔ,hℓ,hw',hp,hp',hsc,hP',hL',hε',ha',hb',hspl,hcnt,hall⟩ :=
    thetaBoxes S A₀ s (fun a => (Z a).map (orbitEmbedding τ γ))
      D₀ hsplit hindex hfreq cosets hq₀ a₁ u M hw ε hε L hL hlimit p₀ j₀
      letter hu M₀ D' hDM h H δ hcost htarget hδ e hJ₀ B hB hP R hR hJ hd budget qG hqG χ hχ
      hdim hsize hb₁ hM hD hH₁ hr₁ hv₁ ha₁ hR₀ hz hv₀ hb ha hX uv ub ua hs hκ hH hH' hj hf
      hB' enum hα a₀ C₁ η z₁ hq hside hm hpoly hl he l₀ hsign hr ht tol
      htol hscale cell mat hdiam hcell hmat hletter left right
  letI := hq'
  refine ⟨q',hq',w,err,lens,widths,P,heq,hx,hΔ,hℓ,hw',hp,hp',hsc,hP',hL',hε',ha',hb',
    hcnt,hall,?_⟩
  intro n' s' x digits C hblock
  refine orbit_of_all_boxes w hd₀ τ γ x Z digits _ _ C (le_max_left _ _)
    (add_nonneg htol htol) err ?_ hblock
  intro a
  obtain ⟨L,E,h₁,h₂,h₃,h₄⟩ := hspl a
  exact ⟨L,E,h₁,h₂,fun i j => (h₃ i j).trans (le_max_right _ _),h₄⟩
end Q484.TraceNext

