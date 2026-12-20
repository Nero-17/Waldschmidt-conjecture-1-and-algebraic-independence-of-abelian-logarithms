import Q484.SingleCrystal.StreamPrincipalPack
import Q484.SingleCrystal.DyadicStreamIndexed
open Q484.General Q484.Compression
open Q484.JointCrystal NumberField
open Q484.HeightGrid Q484.Upper Q484.ExtensionsFull Q484.MovingCompare
namespace Q484.SingleCrystal
open Q484.Quant Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical


open Filter Q484.TraceFull Q484.Scales
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
open Q484.Crystal Q484.Height Q484.Division IsDedekindDomain
open Q484.CompareFull
open Q484.Stopping
set_option exponentiation.threshold 1100
private theorem manyReindexStreamPack {I Copies J Y : Type} [Fintype I] [Fintype Copies] [Fintype J] [Fintype Y]
    {m s D₁ U : ℕ} (eq : Fintype.card J = Fintype.card Y)
    {copies r : ℕ} (hc₀ : Fintype.card Copies = copies) (hr₀ : Fintype.card I = r)
    (h :
      let ρ := ⌊(copies:ℝ)*r*(Fintype.card Y)*((U:ℝ)^500)⁻¹⌋₊
      0 < m*s ∧ 40 ≤ (U:ℝ) ∧ ((m*s:ℕ):ℝ) ≤ U ∧ 0 < D₁ ∧
      Packing (m*s) D₁ U (Fintype.card Copies) (Fintype.card I) (Fintype.card Y) ρ ∧
      ⌊(Fintype.card Copies:ℝ)*Fintype.card I*Fintype.card Y*((U:ℝ)^500)⁻¹⌋₊ ≤ ρ ∧
      D₁ ≤ 2^U ∧ log D₁ / log 2 ≤ (U:ℝ) ∧
      Fintype.card (Fin (Fintype.card Copies) × (I × Y)) + Fintype.card (Fin ρ) ≤ 2^(2*U^2)) :
      let ρ := ⌊(Fintype.card Copies:ℝ)*Fintype.card I*(Fintype.card Y)*((U:ℝ)^500)⁻¹⌋₊
      0 < m*s ∧ 40 ≤ (U:ℝ) ∧ ((m*s:ℕ):ℝ) ≤ U ∧ 0 < D₁ ∧
      Packing (m*s) D₁ U (Fintype.card Copies) (Fintype.card I) (Fintype.card J) ρ ∧
      ⌊(Fintype.card Copies:ℝ)*Fintype.card I*Fintype.card J*((U:ℝ)^500)⁻¹⌋₊ ≤ ρ ∧
      D₁ ≤ 2^U ∧ log D₁ / log 2 ≤ (U:ℝ) ∧
      Fintype.card (Fin (Fintype.card Copies) × (I × J)) + Fintype.card (Fin ρ) ≤ 2^(2*U^2) := by
  subst copies r
  intro ρ
  obtain ⟨hs,hu,hsU,hd,hp,hr,hw,hl,hc⟩ := h
  rw [eq]
  refine ⟨hs,hu,hsU,hd,hp,hr,hw,hl,?_⟩
  rw [Fintype.card_prod,Fintype.card_prod,eq]
  rw [Fintype.card_prod,Fintype.card_prod] at hc
  exact hc

theorem manyStreamPack {seq deg : ℕ → ℕ} (paper : PaperScale seq deg) {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    ∀ᶠ a in atTop,
    let precision := seq a
    let s := gridS k precision
    let N := precision^k
    let x := gridY precision
    let B := ⌈(Q484.Scales.X precision)^3⌉₊
    let U := auxU k precision
    let V := U*((waveIndices x).card+1)
    let J₀ := precision * ⌈smoothR precision⌉₊^(k+65)
    let P₀ := ↥((fullSelectionIndices (Fin k) (Fin B × Fin d))ᶜ)
    let full := collapsedFull P₀ (Fin k → Fin B)
    let total := d^k*full.card
    let slots := k*(B*d)
    ∀ [NeZero N] [Nonempty (Fin B)],
    let W₀ := (Fin k × Fin B → JetIndex d J₀)
    let Y := JetIndex (fullᶜ).card (jetOrder precision) × (((P₀ → ZMod N) × W₀) × (Fin slots → Fin N))
    ∀ {m H : ℕ} {J : Type} [Fintype J] [DecidableEq J], m = total → H = Fintype.card Y → Fintype.card J = H →
    let D₁ := Fintype.card (sliceData H m N s)
    let T₁ := log D₁ + log H + 1 + 7*log 2 + 600*log U
    let r := ⌈exp T₁⌉₊
    let I := Fin r
    let Copies := Fin (uniformActive (N^m) r V)
    0 < H → N^m * H ≤ 2^(U/2) →
    ∀ {Γ : Type} (planar : PlanarInput Γ),
    let ρ := ⌊(Fintype.card Copies:ℝ)*Fintype.card I*H*((U:ℝ)^500)⁻¹⌋₊
    ∃ (hs : 0 < m*s) (hu : 40 ≤ (U:ℝ)) (hsU : ((m*s:ℕ):ℝ) ≤ U),
      0 < D₁ ∧ Packing (m*s) D₁ U (Fintype.card Copies) (Fintype.card I) (Fintype.card J) ρ ∧
      ⌊(Fintype.card Copies:ℝ)*Fintype.card I*Fintype.card J*((U:ℝ)^500)⁻¹⌋₊ ≤ ρ ∧
      D₁ ≤ 2^U ∧ log D₁ / log 2 ≤ (U:ℝ) ∧
      Fintype.card (Fin (Fintype.card Copies) × (I × J)) + Fintype.card (Fin ρ) ≤ 2^(2*U^2) ∧
      0 ≤ (planar.stations hs hu hsU).scale ∧ (planar.stations hs hu hsU).scale ≤ 3 := by
  filter_upwards [streamPrincipalPack paper hk hd] with a box
  intro precision s N x B U V J₀ P₀ full total slots nz nb W₀ Y m H J _ _ heqm heqH heqJ D₁ T₁ r I Copies hH hx Γ planar ρ
  have packed :
      let ρ := ⌊(Fintype.card Copies:ℝ)*Fintype.card I*H*((U:ℝ)^500)⁻¹⌋₊
      0 < m*s ∧ 40 ≤ (U:ℝ) ∧ ((m*s:ℕ):ℝ) ≤ U ∧ 0 < D₁ ∧
      Packing (m*s) D₁ U (Fintype.card Copies) (Fintype.card I) (Fintype.card J) ρ ∧
      ⌊(Fintype.card Copies:ℝ)*Fintype.card I*Fintype.card J*((U:ℝ)^500)⁻¹⌋₊ ≤ ρ ∧
      D₁ ≤ 2^U ∧ log D₁ / log 2 ≤ (U:ℝ) ∧
      Fintype.card (Fin (Fintype.card Copies) × (I × J)) + Fintype.card (Fin ρ) ≤ 2^(2*U^2) := by
    subst heqm heqH
    exact manyReindexStreamPack (I:=I) (Copies:=Copies) (m:=total) (s:=s) (D₁:=D₁) (U:=U) heqJ
      (Fintype.card_fin _) (Fintype.card_fin _) (box hH hx)
  obtain ⟨hs,hu,hsU,hwidth,pack,hρ,hwidthU,hlog,hrows⟩ := packed
  have hb := (planar.stations hs hu hsU).bounds
  exact ⟨hs,hu,hsU,hwidth,pack,hρ,hwidthU,hlog,hrows,hb.1.le,hb.2.trans (by norm_num)⟩
#print axioms manyStreamPack
end Q484.SingleCrystal
