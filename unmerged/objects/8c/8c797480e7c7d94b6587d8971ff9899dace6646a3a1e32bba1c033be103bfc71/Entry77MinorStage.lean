import Q484.SingleCrystal.DyadicStreamNodeSharpStage
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Upper Q484.Stopping
attribute [local instance] primeFact weierstrassAction
noncomputable section
set_option maxHeartbeats 1200000
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (h N : ℕ) (hn : N ≠ 0)

open Q484.Readout Q484.Smooth Q484.Corners

variable {m : ℕ} (e : Fin m ≃ σ)
  (ρ : CoordinateAut (σ) N)

private theorem entry77NodeBoxMul (a b : CoordinateAut (σ) N) (hab : a*b = 1) :
    (LinearMap.toMatrix' a.toLinearMap).submatrix e e *
      (LinearMap.toMatrix' b.toLinearMap).submatrix e e = 1 := by
  have he : a.toLinearMap.comp b.toLinearMap = LinearMap.id := by
    exact congrArg (fun c : CoordinateAut (σ) N => c.toLinearMap) hab
  ext i j
  rw [Matrix.mul_apply]
  refine (Equiv.sum_comp e (fun l => LinearMap.toMatrix' a.toLinearMap (e i) l *
    LinearMap.toMatrix' b.toLinearMap l (e j))).trans ?_
  rw [← Matrix.mul_apply,← LinearMap.toMatrix'_comp,he,LinearMap.toMatrix'_id]
  simp [Matrix.one_apply]

def entry77NodeBoxMatrix : (Matrix (Fin m) (Fin m) (ZMod N))ˣ where
  val := (LinearMap.toMatrix' ρ.toLinearMap).submatrix e e
  inv := (LinearMap.toMatrix' (ρ⁻¹).toLinearMap).submatrix e e
  val_inv := entry77NodeBoxMul N e _ _ (mul_inv_cancel ρ)
  inv_val := entry77NodeBoxMul N e _ _ (inv_mul_cancel ρ)

theorem entry77NodeBoxWord (x : (Fin h → σ) → ZMod N) :
    targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin h)) e)
        (orderedTensor (ZMod N) (σ) h ρ x) =
      curveBoxAction h (entry77NodeBoxMatrix N e ρ)
        (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin h)) e) x) := by
  rw [orderedTensor_apply,curveBoxAction_apply]
  funext i
  exact (Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin h)) e)
    (fun j : (Fin h → σ) =>
      (∏ t, LinearMap.toMatrix' ρ.toLinearMap (e (i t)) (j t)) * x j)).symm

theorem entry77NodeBoxMap (S : AddSubgroup ((Fin h → σ) → ZMod N)) :
    let r := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin h)) e)).toAddMonoidHom
    let a := (orderedTensor (ZMod N) (σ) h ρ).toAddEquiv.toAddMonoidHom
    (S.map a).map r = (S.map r).map (curveBoxAction h
      (entry77NodeBoxMatrix N e ρ)).toAddEquiv.toAddMonoidHom := by
  intro r a
  rw [AddSubgroup.map_map,AddSubgroup.map_map]
  apply congrArg (fun f => S.map f)
  apply AddMonoidHom.ext
  exact entry77NodeBoxWord h N e ρ

theorem entry77NodeBoxLabel [NeZero N] (β : Type) [Fintype β] [DecidableEq β]
    (κ : (ZMod N)ˣ) (S : AddSubgroup ((Fin h → σ) → ZMod N)) :
    let r := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin h)) e)).toAddMonoidHom
    let a := (orderedTensor (ZMod N) (σ) h ρ).toAddEquiv.toAddMonoidHom
    ∃ p : Subtype (allowedLabels β (S.map r : Set ((Fin h → Fin m) → ZMod N))) ≃
          Subtype (allowedLabels β ((S.map a).map r : Set ((Fin h → Fin m) → ZMod N))),
      ∀ l, (p l).val = globalRelabel κ (entry77NodeBoxMatrix N e ρ).val l.val := by
  intro r a
  exact curveBoxLabelEquiv_of_eq β (entry77NodeBoxMatrix N e ρ) κ (S.map r) ((S.map a).map r)
    (entry77NodeBoxMap h N e ρ S)

end
end Q484.JointCrystal

open Q484.FourierCut
open Q484.Criterion Q484.Tensor Q484.Scales
noncomputable section
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.General Q484.Upper Q484.Height Q484.Crystal
open Q484.Smooth Q484.Stopping Q484.Main
open Q484.Corners Q484.Compression Q484.Readout Q484.Arch Matrix
open scoped Classical Fin.CommRing
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true

variable {β K : Type} [Field K] [NumberField K] {r : ℕ}
    [Fintype β] [DecidableEq β]
    {N k d : ℕ} [NeZero N]

    {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I]
    (h : Fin d ≃ I)
    (ρ : Γ →* CoordinateAut (I) N)
    (M₁ : Matrix (Fin d) (Fin d) ℂ)
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "P₁" => ↥((fullSelectionIndices (Fin r) (β × Fin d))ᶜ)
local notation "F₁" => (collapsedFull P₁ ((Fin r) → β))
local notation "S₁" => allSelections (Fin r) (β × Fin d)
local notation "ι₀" => (Fin r → I)
theorem entry77MovingWideOnConjugates (m J : ℕ) (S₀ : AddSubgroup (((Fin r) → I) → ZMod N)) (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    {Ξ : Type} (e : Fin k ≃ (Fin r) × β × Fin d)
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k)) (admissible : Ξ → Prop)
    (s : Ξ → ℤ)
    (hright : ∀ l, admissible l → ∀ mask, letter l = Sum.inr mask → s l = 1 ∨ s l = -1)
    (J₀ side : ℕ) (x P Pwide Wmax : ℝ)
    (ψ : Γ → K →+* ℂ)
    (Z : Ξ × ((Fin r) × β) → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (L H b : ℕ) (K₁ : ℝ)
    (hx : 2 ≤ x) (hr : 4 * ⌈x⌉₊^3 * Fintype.card (Fin r × β) ≤ ⌈x⌉₊^8)
    (hp : 0 < side) (hs : side ≤ N) (hb : 4 * ⌈x⌉₊^3 * (4*k*L) ≤ side)
    (hbound : 0 ≤ Wmax) (hK : 0 ≤ K₁)
    (hm : ((2 * (m : ℝ)^2 + 1)^d * 2^H) ^ Fintype.card (Fin r × β) ≤ Wmax)
    (hδ : (Fintype.card (Fin r × β) : ℝ) * (1/2:ℝ)^b *
      (((2 * (m : ℝ)^2 + 1)^d * 2^H) * (1 + K₁ * L)^J₀ +
        (1/2:ℝ)^b)^(Fintype.card (Fin r × β) - 1) ≤ (2:ℝ)^(-3*P))
    (hL : L ≤ m ^ 2) (hv : ∀ i, (∑ j, ‖symbolDirections M₁ i j‖) * (2 * Real.pi) ≤ K₁)
    (bad chart : Finset (Fin d → ZMod N)) (keep : (Fin d → ZMod N) → Prop)
    (hbad : bad.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod N))
    (hc : chart.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod N))
    (hk : ∀ y ∉ chart, keep y)
    {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hpoint : ∀ y ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N y)) Ωᶜ)
    {σ : Type} (z : (Fin d → ℂ) → σ → ℂ)
    (event : Γ → Prop) (hz : ∀ g₀ : Γ, event g₀ → let perm := (curveBoxTransport (entry77NodeBoxMatrix N h (ρ g₀)).val (entry77NodeBoxMatrix N h (ρ g₀)).isUnit).toEquiv
      ∀ l, admissible l → ∀ f, letter l = Sum.inl f → ∀ a : Fin r × β,
      ∃ (p : MvPolynomial σ K) (coeff : G → (Fin d → ℕ) → K),
        Z (l,a) = shiftedJet (jetIndices d J₀) (globalJetOrder G d J₀) 1 coeff ∧
        retainedJets Ω η L H b J₀ (symbolDirections M₁) (conjugatePolynomial (ψ g₀) p z) ∧
        ∀ y : Fin d → ZMod N, keep y →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm y))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          ψ g₀ (coeff (Multiplicative.ofAdd y) i) =
            holoMultiDeriv (symbolDirections M₁) i (conjugatePolynomial (ψ g₀) p z)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm y)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ))
    (χ₀ : G → G →* Kˣ) (hinj : Function.Injective χ₀) (hχ : ∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b)
    (hmain : ∀ y z : G, (χ₀ y z : K) = ζ ^ (∑ i, y.toAdd i * z.toAdd i).val)
    (w : ↥(allSelections (Fin r) (β × Fin d)) → P₁ ⊕ ((Fin r) → β) → K)
    (direction : Γ → (Fin r → Fin d) → ℂ)
    (hw : ∀ g₀ : Γ, event g₀ → ∀ c j, ψ g₀ (w c j) = expandMatrix (fullSelectionIndices (Fin r) (β × Fin d))
      (fullDirectionMatrix β (direction g₀)) c j)
    (den : ℕ) (hden : ∀ i j, (den : K) * w i j ∈ (integralClosure ℤ K).toSubring)
    (bound : ℝ) (hbound₀ : 0 ≤ bound) (hall : ∀ τ : K →+* ℂ, ∀ i j, ‖τ (w i j)‖ ≤ bound) :
    let e₀ := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin r)) h)).toAddMonoidHom
    let P₀ := allowedLabels β (S₀.map e₀ : Set _)
    let χ := fun _ : (Fin r) × β => χ₀
    let Q₀ := fun _ : (Fin r) × β => fun x : G => x.toAdd
    let A := letterBlocks («G» := G) P₀ F₁ m J J₀ letter s Z w χ ζ Q₀
    let M₀ := fun _ : Fin r => M₁
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P)
    ∀ g₀ : Γ, event g₀ →
    let Sg := S₀.map (orderedTensor (ZMod N) (I) r (ρ g₀)).toAddEquiv.toAddMonoidHom
    BoxWideFiber (Pwide := Pwide) (m := m) (J := J) (J₀ := J₀) («G» := G) (k := k)
      (Equiv.arrowCongr (Equiv.refl (Fin r)) h) Sg s P₀ (ψ g₀) A admissible M₀ (direction g₀) side R tol Wmax := by
  intro e₀ P₀ χ Q₀ A M₀ R tol g₀ hev Sg
  obtain ⟨κ,hζ',he⟩ := shiftStandardUnit τ₀ ζ hζ h₀ (ψ g₀)
  obtain ⟨p,hlabel⟩ := entry77NodeBoxLabel r N h (ρ g₀) β κ S₀
  refine boxWideFiber_of_letters (Pwide := Pwide) (J₀ := J₀) (m := m) (J := J) («G» := G) (k := k)
    (Equiv.arrowCongr (Equiv.refl (Fin r)) h) Sg s P₀ (ψ g₀) A letter admissible M₀ (direction g₀) e side R tol
    (fun _ => curveBoxDual (entry77NodeBoxMatrix N h (ρ g₀)).val (entry77NodeBoxMatrix N h (ρ g₀)).isUnit κ) (fun _ => curveBoxDual_bijective (entry77NodeBoxMatrix N h (ρ g₀)).val (entry77NodeBoxMatrix N h (ρ g₀)).isUnit κ)
    χ (fun _ => hinj) p κ ((entry77NodeBoxMatrix N h (ρ g₀)).val) hlabel ζ hζ' Q₀
    (fun _ => curveBoxDual_matrix (entry77NodeBoxMatrix N h (ρ g₀)).val (entry77NodeBoxMatrix N h (ρ g₀)).isUnit κ)
    (fun _ => curveBoxDual_mul (entry77NodeBoxMatrix N h (ρ g₀)).val (entry77NodeBoxMatrix N h (ρ g₀)).isUnit κ) (fun _ => hχ)
    w (hw g₀ hev) den hden hbound₀ hall Wmax ?_
    (fun l hl mask heq => ⟨hright l hl mask heq,
      letterBlocks_right («G» := G) P₀ F₁ m J J₀ letter s Z w χ ζ Q₀ l mask heq⟩)
  let perm := (curveBoxTransport (entry77NodeBoxMatrix N h (ρ g₀)).val (entry77NodeBoxMatrix N h (ρ g₀)).isUnit).toEquiv
  obtain ⟨hu,hu',hkeep⟩ := curveBoxUnion perm bad chart keep hbad hc hk hpoint
  refine curveBoxPresented (Sg.map e₀) P₀ (ψ g₀) letter s admissible Z w χ ζ Q₀
    (fun _ => curveBoxDual (entry77NodeBoxMatrix N h (ρ g₀)).val (entry77NodeBoxMatrix N h (ρ g₀)).isUnit κ)
    (fun _ => curveBoxDual_bijective (entry77NodeBoxMatrix N h (ρ g₀)).val (entry77NodeBoxMatrix N h (ρ g₀)).isUnit κ) M₁ e p
    (fun _ => curveBoxDual_mul (entry77NodeBoxMatrix N h (ρ g₀)).val (entry77NodeBoxMatrix N h (ρ g₀)).isUnit κ) (fun _ => hχ)
    x hx side L perm (bad ∪ chart.map perm.toEmbedding) hu hr hp hs hb hbound hK hm hδ hL
    (fun _ => curveBoxPhase (entry77NodeBoxMatrix N h (ρ g₀)).val (entry77NodeBoxMatrix N h (ρ g₀)).isUnit κ (ψ g₀) ζ hζ' χ₀ hmain)
    hv hu' z ?_
  intro l hl f hf' a
  obtain ⟨p',coeff,he',hret,hjet⟩ := hz g₀ hev l hl f hf' a
  exact ⟨p',coeff,he',hret,fun g hg => hjet g.toAdd (hkeep _ hg) (hu' _ hg)⟩
end Q484.JointCrystal






#print axioms Q484.JointCrystal.entry77MovingWideOnConjugates
end

open Q484.FourierCut
open Q484.Criterion Q484.Tensor Q484.Scales
noncomputable section
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.General Q484.Upper Q484.Height Q484.Crystal
open Q484.Smooth Q484.Stopping Q484.Main
open Q484.Corners Q484.Compression Q484.Readout Q484.Arch Matrix
open scoped Classical Fin.CommRing
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true

variable {T β K : Type} [Field K] [NumberField K] {r : ℕ}
    [Fintype β] [DecidableEq β]
    {N k d : ℕ} [NeZero N]

    {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I]
    (h : Fin d ≃ I)
    (ρ : Γ →* CoordinateAut (I) N)
    (M₁ : Matrix (Fin d) (Fin d) ℂ)
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "P₁" => ↥((fullSelectionIndices (Fin r) (β × Fin d))ᶜ)
local notation "F₁" => (collapsedFull P₁ ((Fin r) → β))
local notation "S₁" => allSelections (Fin r) (β × Fin d)
local notation "ι₀" => (Fin r → I)
local notation "Ξ" => (T × ((Fin r → ℤ) ⊕ Finset (Fin r)))
theorem entry77MovingWideOnAtScale (m J : ℕ) (S₀ : AddSubgroup (((Fin r) → I) → ZMod N)) (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (e : Fin k ≃ (Fin r) × β × Fin d) (slot : T → Fin r ↪ Fin k)
    (J₀ side : ℕ) (x P Pwide Wmax : ℝ) (ψ : Γ → K →+* ℂ)
    (Z : Ξ × ((Fin r) × β) → Matrix (JetIndex d J₀ × (Fin d → ZMod N))
      (JetIndex d J₀ × (Fin d → ZMod N)) K)
    (L H b : ℕ)
    (budget :
      let t₀ := Fintype.card (Fin r × β)
      let mass := (2*(m:ℝ)^2+1)^d*(2:ℝ)^H
      2 ≤ x ∧ 4*⌈x⌉₊^3*t₀ ≤ ⌈x⌉₊^8 ∧ 0 < side ∧ side ≤ N ∧
      (∀ {k₃ : ℕ}, (Fin k₃ ≃ Fin r × β × Fin d) → 4*⌈x⌉₊^3*(4*k₃*L) ≤ side) ∧
      0 ≤ Wmax ∧ (L ≤ m^2 → mass^t₀ ≤ Wmax ∧
        (t₀:ℝ)*(1/2:ℝ)^b*(mass*(1+fourierRowBound (symbolDirections M₁)*L)^J₀+
          (1/2:ℝ)^b)^(t₀-1) ≤ (2:ℝ)^(-3*P)))
    (hL : L ≤ m ^ 2)
    (bad chart : Finset ((Fin d → ZMod N))) (keep : (Fin d → ZMod N) → Prop)
    (hbad : bad.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)))
    (hc : chart.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)))
    (hk : ∀ y ∉ chart, keep y)
    {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hpoint : ∀ y ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N y)) Ωᶜ)
    {σ : Type} (z : (Fin d → ℂ) → σ → ℂ)
    (event : Γ → Prop) (hz : ∀ g₀ : Γ, event g₀ → let perm := (curveBoxTransport (entry77NodeBoxMatrix N h (ρ g₀)).val (entry77NodeBoxMatrix N h (ρ g₀)).isUnit).toEquiv
      ∀ l : Ξ × (Fin r × β),
      ∃ (p : MvPolynomial σ K) (coeff : (Fin d → ZMod N) → (Fin d → ℕ) → K),
        Z l = shiftedJet (jetIndices d J₀) (globalJetOrder ((Fin d → ZMod N)) d J₀) 1 coeff ∧
        retainedJets Ω η L H b J₀ (symbolDirections M₁) (conjugatePolynomial (ψ g₀) p z) ∧
        ∀ y : (Fin d → ZMod N), keep y →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm y))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          ψ g₀ (coeff y i) =
            holoMultiDeriv (symbolDirections M₁) i (conjugatePolynomial (ψ g₀) p z)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm y)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ))
    (χ₀ : G → G →* Kˣ) (hinj : Function.Injective χ₀) (hχ : ∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b)
    (hmain : ∀ y z : G, (χ₀ y z : K) = ζ ^ (∑ i, y.toAdd i * z.toAdd i).val)
    (w : ↥(allSelections (Fin r) (β × Fin d)) → P₁ ⊕ ((Fin r) → β) → K)
    (direction : Γ → (Fin r → Fin d) → ℂ)
    (hw : ∀ g₀ : Γ, event g₀ → ∀ c j, ψ g₀ (w c j) = expandMatrix (fullSelectionIndices (Fin r) (β × Fin d))
      (fullDirectionMatrix β (direction g₀)) c j)
    (den : ℕ) (hden : ∀ i j, (den : K) * w i j ∈ (integralClosure ℤ K).toSubring)
    (bound : ℝ) (hbound₀ : 0 ≤ bound) (hall : ∀ τ : K →+* ℂ, ∀ i j, ‖τ (w i j)‖ ≤ bound) :
    let e₀ := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin r)) h)).toAddMonoidHom
    let P₀ := allowedLabels β (S₀.map e₀ : Set _)
    let χ := fun _ : (Fin r) × β => χ₀
    let Q₀ := fun _ : (Fin r) × β => fun x : G => x.toAdd
    let A := letterBlocks («G» := G) P₀ F₁ m J J₀ (towerLetter slot) towerSign Z w χ ζ Q₀
    let M₀ := fun _ : Fin r => M₁
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P)
    ∀ g₀ : Γ, event g₀ →
    let Sg := S₀.map (orderedTensor (ZMod N) (I) r (ρ g₀)).toAddEquiv.toAddMonoidHom
    BoxWideFiber (Pwide := Pwide) (m := m) (J := J) (J₀ := J₀) («G» := G) (k := k)
      (Equiv.arrowCongr (Equiv.refl (Fin r)) h) Sg towerSign P₀ (ψ g₀) A (fun l => boundedLetter m l.2) M₀ (direction g₀) side R tol Wmax := by
  obtain ⟨hx,hr,hp,hs,hb,hbound,hbudget⟩ := budget
  obtain ⟨hm,hδ⟩ := hbudget hL
  obtain ⟨hK,hv⟩ := fourierRowBound_spec (symbolDirections M₁)
  refine entry77MovingWideOnConjugates (r:=r) h ρ M₁ m J S₀ τ₀ ζ hζ h₀ e
    (towerLetter slot) (fun l => boundedLetter m l.2) towerSign (fun l _ _ _ => towerSign_eq l)
    J₀ side x P Pwide Wmax ψ Z L H b _ hx hr hp hs (hb e) hbound hK.le hm hδ hL hv
    bad chart keep hbad hc hk hpoint z event ?_ χ₀ hinj hχ hmain w direction hw den hden bound hbound₀ hall
  intro g₀ hev perm l _ _ _ a
  obtain ⟨p,coeff,he,hret,hderiv⟩ := hz g₀ hev (l,a)
  exact ⟨p,fun g => coeff g.toAdd,he,hret,hderiv⟩
end Q484.JointCrystal






#print axioms Q484.JointCrystal.entry77MovingWideOnAtScale
end

open Q484.FourierCut
open Q484.Criterion Q484.Tensor Q484.Scales
noncomputable section
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.General Q484.Upper Q484.Height Q484.Crystal
open Q484.Smooth Q484.Stopping Q484.Main
open Q484.Corners Q484.Compression Q484.Readout Q484.Arch Matrix
open scoped Classical Fin.CommRing
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true

variable {T β K : Type} [Field K] [NumberField K] {r : ℕ}
    [Fintype β] [DecidableEq β]
    {N k d : ℕ} [NeZero N]

    {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I]
    (h : Fin d ≃ I)
    (ρ : Γ →* CoordinateAut (I) N)
    (M₁ : Matrix (Fin d) (Fin d) ℂ)
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "P₁" => ↥((fullSelectionIndices (Fin r) (β × Fin d))ᶜ)
local notation "F₁" => (collapsedFull P₁ ((Fin r) → β))
local notation "S₁" => allSelections (Fin r) (β × Fin d)
local notation "ι₀" => (Fin r → I)
local notation "Ξ" => (T × ((Fin r → ℤ) ⊕ Finset (Fin r)))
theorem entry77MovingSharpStage [Nonempty β] (m J : ℕ) (S₀ : AddSubgroup (((Fin r) → I) → ZMod N)) (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (e : Fin k ≃ (Fin r) × β × Fin d) (slot : T → Fin r ↪ Fin k)
    (J₀ side : ℕ) (x P power Wmax : ℝ) (ψ : Γ → K →+* ℂ)
    (Z : Ξ × ((Fin r) × β) → Matrix (JetIndex d J₀ × (Fin d → ZMod N))
      (JetIndex d J₀ × (Fin d → ZMod N)) K)
    (L H b : ℕ)
    (budget :
      let t₀ := Fintype.card (Fin r × β)
      let mass := (2*(m:ℝ)^2+1)^d*(2:ℝ)^H
      2 ≤ x ∧ 4*⌈x⌉₊^3*t₀ ≤ ⌈x⌉₊^8 ∧ 0 < side ∧ side ≤ N ∧
      (∀ {k₃ : ℕ}, (Fin k₃ ≃ Fin r × β × Fin d) → 4*⌈x⌉₊^3*(4*k₃*L) ≤ side) ∧
      0 ≤ Wmax ∧ (L ≤ m^2 → mass^t₀ ≤ Wmax ∧
        (t₀:ℝ)*(1/2:ℝ)^b*(mass*(1+fourierRowBound (symbolDirections M₁)*L)^J₀+
          (1/2:ℝ)^b)^(t₀-1) ≤ (2:ℝ)^(-3*P*x^power)))
    (hL : L ≤ m ^ 2)
    (bad chart : Finset ((Fin d → ZMod N))) (keep : (Fin d → ZMod N) → Prop)
    (hbad : bad.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)))
    (hc : chart.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)))
    (hk : ∀ y ∉ chart, keep y)
    {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hpoint : ∀ y ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N y)) Ωᶜ)
    {σ : Type} (z : (Fin d → ℂ) → σ → ℂ)
    (event : Γ → Prop) (hz : ∀ g₀ : Γ, event g₀ → let perm := (curveBoxTransport (entry77NodeBoxMatrix N h (ρ g₀)).val (entry77NodeBoxMatrix N h (ρ g₀)).isUnit).toEquiv
      ∀ l : Ξ × (Fin r × β),
      ∃ (p : MvPolynomial σ K) (coeff : (Fin d → ZMod N) → (Fin d → ℕ) → K),
        Z l = shiftedJet (jetIndices d J₀) (globalJetOrder ((Fin d → ZMod N)) d J₀) 1 coeff ∧
        retainedJets Ω η L H b J₀ (symbolDirections M₁) (conjugatePolynomial (ψ g₀) p z) ∧
        ∀ y : (Fin d → ZMod N), keep y →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm y))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          ψ g₀ (coeff y i) =
            holoMultiDeriv (symbolDirections M₁) i (conjugatePolynomial (ψ g₀) p z)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm y)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ))
    (χ₀ : G → G →* Kˣ) (hinj : Function.Injective χ₀) (hχ : ∀ a b, χ₀ (a*b) = χ₀ a * χ₀ b)
    (hmain : ∀ y z : G, (χ₀ y z : K) = ζ ^ (∑ i, y.toAdd i * z.toAdd i).val)
    (w : ↥(allSelections (Fin r) (β × Fin d)) → P₁ ⊕ ((Fin r) → β) → K)
    (direction : Γ → (Fin r → Fin d) → ℂ)
    (hw : ∀ g₀ : Γ, event g₀ → ∀ c j, ψ g₀ (w c j) = expandMatrix (fullSelectionIndices (Fin r) (β × Fin d))
      (fullDirectionMatrix β (direction g₀)) c j)
    (den : ℕ) (hden : ∀ i j, (den : K) * w i j ∈ (integralClosure ℤ K).toSubring)
    (bound : ℝ) (hbound₀ : 0 ≤ bound) (hall : ∀ τ : K →+* ℂ, ∀ i j, ‖τ (w i j)‖ ≤ bound) :
    let e₀ := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin r)) h)).toAddMonoidHom
    let P₀ := allowedLabels β (S₀.map e₀ : Set _)
    let χ := fun _ : (Fin r) × β => χ₀
    let Q₀ := fun _ : (Fin r) × β => fun x : G => x.toAdd
    let A := letterBlocks («G» := G) P₀ F₁ m J J₀ (towerLetter slot) towerSign Z w χ ζ Q₀
    let M₀ := fun _ : Fin r => M₁
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P*x^power)
    ∀ g₀ : Γ, event g₀ →
    let Sg := S₀.map (orderedTensor (ZMod N) (I) r (ρ g₀)).toAddEquiv.toAddMonoidHom
    BoxSharpStageInput (sharpδ := (2:ℝ)^(-4*P*x^power)) (Pwide := P) (m := m) (J := J) (J₀ := J₀) («G» := G) (k := k)
      (Equiv.arrowCongr (Equiv.refl (Fin r)) h) Sg P₀ (ψ g₀) M₀ (direction g₀) side R tol A Wmax := by
  have model :=
    entry77MovingWideOnAtScale (r:=r) h ρ M₁ m J S₀ τ₀ ζ hζ h₀ e slot J₀ side x (P*x^power) P Wmax ψ Z L H b
      (by simpa only [mul_assoc (-3:ℝ) P] using budget) hL bad chart keep hbad hc hk hpoint z event hz χ₀ hinj hχ hmain w direction hw den hden bound hbound₀ hall
  intro e₀ P₀ χ Q₀ A M₀ R tol g₀ hev Sg
  unfold tol
  rw [mul_assoc (-3:ℝ) P]
  exact boxSharpStageInput (sharpδ := (2:ℝ)^(-4*P*x^power)) (Pwide := P) (m := m) (J := J) (J₀ := J₀) («G» := G) (k := k)
    (Equiv.arrowCongr (Equiv.refl (Fin r)) h) Sg P₀ (ψ g₀) M₀ (direction g₀) side R ((2:ℝ)^(-3*(P*x^power))) A Wmax
    (model g₀ hev)

end Q484.JointCrystal


#print axioms Q484.JointCrystal.entry77MovingSharpStage
end

open Q484.SingleCrystal Q484.CompareFull Q484.Mixed Q484.Local
open Q484.FourierCut
open Q484.Criterion Q484.Tensor Q484.Scales
noncomputable section
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.General Q484.Upper Q484.Height Q484.Crystal
open Q484.Smooth Q484.Stopping Q484.Main
open Q484.Corners Q484.Compression Q484.Readout Q484.Arch Matrix
open scoped Classical Fin.CommRing
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 40000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true

variable {T β K : Type} [Field K] [NumberField K] {r : ℕ}
    [Fintype β] [DecidableEq β]
    {N k d : ℕ} [NeZero N]

    {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I]
    (h : Fin d ≃ I)
    (ρ : Γ →* CoordinateAut (I) N)
    (M₁ : Matrix (Fin d) (Fin d) ℂ)
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "P₁" => ↥((fullSelectionIndices (Fin r) (β × Fin d))ᶜ)
local notation "F₁" => (collapsedFull P₁ ((Fin r) → β))
local notation "S₁" => allSelections (Fin r) (β × Fin d)
local notation "ι₀" => (Fin r → I)
local notation "Ξ" => (T × ((Fin r → ℤ) ⊕ Finset (Fin r)))
theorem entry77NodeSharpStage [Nonempty β] (m J : ℕ) (S₀ : AddSubgroup (((Fin r) → I) → ZMod N)) (τ₀ : K →+* ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (e : Fin k ≃ (Fin r) × β × Fin d) (slot : T → Fin r ↪ Fin k)
    (J₀ side : ℕ) (x P power Wmax : ℝ) (ψ : Γ → K →+* ℂ)
    {V : Type} (y : V → K) (π : Equiv.Perm G)
    (poly : BoundedFrequency d m → G → (Fin d → ℕ) → MvPolynomial V K)
    (w : (Fin r → Fin d) → MvPolynomial V K)
    (pick : T → Fin r → β × Fin d) (t : T)
    (χ₀ : G → G →* Kˣ) (hχ : ∀ a b : G, (χ₀ a b : K) = ζ ^ (∑ i, a.toAdd i * b.toAdd i).val)
    (L H b : ℕ)
    (budget :
      let t₀ := Fintype.card (Fin r × β)
      let mass := (2*(m:ℝ)^2+1)^d*(2:ℝ)^H
      2 ≤ x ∧ 4*⌈x⌉₊^3*t₀ ≤ ⌈x⌉₊^8 ∧ 0 < side ∧ side ≤ N ∧
      (∀ {k₃ : ℕ}, (Fin k₃ ≃ Fin r × β × Fin d) → 4*⌈x⌉₊^3*(4*k₃*L) ≤ side) ∧
      0 ≤ Wmax ∧ (L ≤ m^2 → mass^t₀ ≤ Wmax ∧
        (t₀:ℝ)*(1/2:ℝ)^b*(mass*(1+fourierRowBound (symbolDirections M₁)*L)^J₀+
          (1/2:ℝ)^b)^(t₀-1) ≤ (2:ℝ)^(-3*P*x^power)))
    (hL : L ≤ m ^ 2)
    (bad chart : Finset ((Fin d → ZMod N))) (keep : (Fin d → ZMod N) → Prop)
    (hbad : bad.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)))
    (hc : chart.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card ((Fin d → ZMod N)))
    (hk : ∀ y ∉ chart, keep y)
    {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hpoint : ∀ y ∉ bad, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N y)) Ωᶜ)
    {σ : Type} (z : (Fin d → ℂ) → σ → ℂ)
    (event : Γ → Prop) (hz : ∀ g₀ : Γ, event g₀ → let perm := (curveBoxTransport (entry77NodeBoxMatrix N h (ρ g₀)).val (entry77NodeBoxMatrix N h (ρ g₀)).isUnit).toEquiv
      retainedJets Ω η L H b J₀ (symbolDirections M₁) (conjugatePolynomial (ψ g₀) 1 z) ∧
      ∀ u, ∃ p : MvPolynomial σ K,
        retainedJets Ω η L H b J₀ (symbolDirections M₁) (conjugatePolynomial (ψ g₀) p z) ∧
        ∀ a : G, keep a.toAdd →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          ψ g₀ (MvPolynomial.eval y (poly u (π a) i)) =
            holoMultiDeriv (symbolDirections M₁) i (conjugatePolynomial (ψ g₀) p z)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ)) :
    let e₀ := (targetEquiv N (Equiv.arrowCongr (Equiv.refl (Fin r)) h)).toAddMonoidHom
    let P₀ := allowedLabels β (S₀.map e₀ : Set _)
    let χ := fun _ : (Fin r) × β => χ₀
    let Q₀ := fun _ : (Fin r) × β => fun x : G => x.toAdd
    let op := fun u => waveShear (productPerm d J₀ π) (productJet J₀ (poly u))
    let base := fun a => (modelReplacement P₀ F₁ m J J₀ (fun _ => op) w χ ζ Q₀ a).map (MvPolynomial.eval y)
    let A := fun l => ((rawExpansion (m:=m) e pick t l).map base).prod
    let M₀ := fun _ : Fin r => M₁
    let direction := fun g₀ i => ψ g₀ (MvPolynomial.eval y (w i))
    let R := ⌈x⌉₊
    let tol := (2:ℝ)^(-3*P*x^power)
    ∀ g₀ : Γ, event g₀ →
    let Sg := S₀.map (orderedTensor (ZMod N) (I) r (ρ g₀)).toAddEquiv.toAddMonoidHom
    BoxSharpStageInput (sharpδ := (2:ℝ)^(-4*P*x^power)) (Pwide := P) (m := m) (J := J) (J₀ := J₀) («G» := G) (k := k)
      (Equiv.arrowCongr (Equiv.refl (Fin r)) h) Sg P₀ (ψ g₀) M₀ (direction g₀) side R tol A Wmax := by
  let coeff := fun l : Ξ × (Fin r × β) =>
    Sum.elim (fun f => if l.2.2 = (pick l.1.1 l.2.1).1 then
      fun a i => MvPolynomial.eval y (poly (activeFrequency (m:=m) e (pick l.1.1) f l.2) (π a) i)
      else fun (_ : G) i => if i = 0 then (1:K) else 0)
      (fun _ => fun (_ : G) i => if i = 0 then (1:K) else 0) l.1.2
  let Z := fun l => productJet J₀ (coeff l)
  have hdata : ∀ g₀ : Γ, event g₀ →
      let perm := (curveBoxTransport (entry77NodeBoxMatrix N h (ρ g₀)).val (entry77NodeBoxMatrix N h (ρ g₀)).isUnit).toEquiv
      ∀ l, ∃ (p : MvPolynomial σ K) (c : G → (Fin d → ℕ) → K),
        Z l = productJet J₀ c ∧
        retainedJets Ω η L H b J₀ (symbolDirections M₁) (conjugatePolynomial (ψ g₀) p z) ∧
        ∀ a : G, keep a.toAdd →
          3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd))) Ωᶜ →
          ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J₀ →
          ψ g₀ (c a i) =
            holoMultiDeriv (symbolDirections M₁) i (conjugatePolynomial (ψ g₀) p z)
              (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd)) j : ℂ)) / ∏ j, ((i j).factorial : ℂ) := by
    intro g₀ hev perm
    exact streamManyJetData e pick π poly y (ψ g₀) Ω η (symbolDirections M₁) z
      (fun a => keep a.toAdd) (fun a => Q484.FourierCut.gridPoint (torsionEquiv d N (perm a.toAdd)))
      (hz g₀ hev).1 (hz g₀ hev).2
  obtain ⟨χ',hinj,hpair,hformula⟩ := curveBoxCharacter d τ₀ ζ hζ h₀
  have hc' := streamCharacterUnique ζ χ' χ₀ hformula hχ
  subst χ'
  let W := movingDirection β (fun i => MvPolynomial.eval y (w i))
  obtain ⟨den,bound,_,hden,hbound,hall⟩ := movingDirection_bounds W
  intro e₀ P₀ χ Q₀ op base A M₀ direction R tol g₀ hev Sg
  have hw : ∀ g : Γ, event g → ∀ c j, ψ g (W c j) =
      expandMatrix (fullSelectionIndices (Fin r) (β × Fin d))
        (fullDirectionMatrix β (direction g)) c j := by
    intro g _ i j
    exact congrFun (congrFun (movingDirection_map β (fun i => MvPolynomial.eval y (w i)) (ψ g)) i) j
  have ha : A = letterBlocks P₀ F₁ m J J₀ (towerLetter slot) towerSign Z W χ ζ Q₀ :=
    streamNodeExpansion P₀ F₁ m J J₀ π poly w χ ζ Q₀ e pick t y slot τ₀
  rw [ha]
  exact entry77MovingSharpStage (r:=r) h ρ M₁ m J S₀ τ₀ ζ hζ h₀ e slot J₀ side x P power Wmax ψ Z L H b
    budget hL bad chart keep hbad hc hk hpoint z event hdata χ₀ hinj hpair hχ W direction hw
    den hden bound hbound hall g₀ hev

#print axioms entry77NodeSharpStage
end Q484.JointCrystal
end
