import Q484.Katz.Entry77MinorPackActual
import Q484.SingleCrystal.ChainWindowIndex
namespace Q484.JointCrystal
open Q484.Main Q484.Katz Q484.Spectral
open Q484.Corners Q484.Upper Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout Q484.Scales
open Q484.Criterion Q484.MovingCompare Q484.Stopping Real Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

theorem entry75JinPacking {κ : Type} [Fintype κ] [DecidableEq κ]
    {j d : ℕ} (hj : 2 ≤ j) (hd : 0 < d) (e : (Fin j → Fin d) ≃ κ)
    {Γ : Type} (planar : PlanarInput Γ)
    {F : ℕ → Set (κ → ℤ)} {pool : ℕ → Finset ℕ} [∀ i, ∀ l : ↥(pool i), Fact l.val.Prime]
    {q deg : ℕ → ℕ} (scale : PaperScale (fun i => sampledIndex (F i) (pool i) (q i)) deg)
    {word : κ} {w : κ → ℂ} {p : ℕ} {n : ℕ → ℕ}
    (selected : ∀ᶠ i in atTop, ConditionedAt word w (F i) (pool i) p j (n i) (q i)) :
    ∀ᶠ i in atTop,
    let M := sampledIndex (F i) (pool i) (q i)
    let R := smoothR M
    let A := auxU j M
    let N := M^j
    let x := gridY M
    let J := jetOrder M
    let b := d^j
    let β := Fin ⌈X M^3⌉₊
    let k := j*(⌈X M^3⌉₊*d)
    let J₀ := M*⌈R⌉₊^(j+65)
    let G := Multiplicative (Fin d → ZMod N)
    ∀ [Nonempty β] [NeZero N] (haux : q i ∣ N) (hdv : ∀ l : ↥(pool i), l.val ∣ N)
      (C : ∀ l : ↥(pool i), Submodule (ZMod l.val) (κ → ZMod l.val))
      (h : ∀ l, IsCompl (reducedEquationLattice l.val (F i)) (C l))
      (z : ∀ l, C l →ₗ[ZMod l.val] reducedEquationLattice l.val (F i))
      (idx : Fin k ≃ Fin j × β × Fin d),
    let S := samplingSubgroup word (pool i) haux hdv (fun l => pulledGraph (h l) (z l))
    let P₀ := allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((Fin j → Fin d) → ZMod N))
    let P₁ := ↥((fullSelectionIndices (Fin j) (β × Fin d))ᶜ)
    let W₀ := (Fin j × β → JetIndex d J₀)
    let W := (P₁ → ZMod N) × W₀
    let full := collapsedFull P₁ (Fin j → β)
    let X := Subtype P₀ × ((RetainedBox full M J × (Fin j × β → G)) × W₀)
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    let V₀ := A*((waveIndices x).card+1)
    let total := b*full.card
    let s := gridS j M
    let H := Fintype.card Y
    let D := Fintype.card (sliceData H total N s)
    let T := log D + log H + 1 + 7*log 2 + 600*log A
    let r := ⌈exp T⌉₊
    let a := uniformActive (N^total) r V₀
    let ρ := ⌊(a:ℝ)*r*H*((A:ℝ)^500)⁻¹⌋₊
    ∃ (hs : 0 < total*s) (hu : 40 ≤ (A:ℝ)) (hsU : ((total*s:ℕ):ℝ) ≤ A),
      0 ≤ (planar.stations hs hu hsU).scale ∧ (planar.stations hs hu hsU).scale ≤ 3 ∧
      total*s+1 ≤ A ∧ S.index = M ∧
    0 < Fintype.card X ∧ Fintype.card X ≤ 2^(A/2) ∧
    Fintype.card X = N^total * H ∧
    0 < H ∧ 0 < total ∧ 0 < total*s ∧ 40 ≤ (A:ℝ) ∧ ((total*s:ℕ):ℝ) ≤ A ∧ 0 < D ∧
    Packing (total*s) D A (Fintype.card (Fin a)) (Fintype.card (Fin r)) (Fintype.card Y) ρ ∧
    ⌊(Fintype.card (Fin a):ℝ)*Fintype.card (Fin r)*Fintype.card Y*((A:ℝ)^500)⁻¹⌋₊ ≤ ρ ∧
    D ≤ 2^A ∧ log D / log 2 ≤ (A:ℝ) ∧
    Fintype.card (Fin (Fintype.card (Fin a)) × (Fin r × Y)) + Fintype.card (Fin ρ) ≤ 2^(2*A^2) ∧
    Fintype.card Y ≤ 2^(2*A^2) ∧
    0 < r ∧ j*(3*2^j) ≤ A ∧ (r:ℝ) ≤ 2*exp T ∧
    exp T ≤ (deg i:ℝ)^(((1/2:ℝ)/4)*full.card) ∧ r*V₀^1000 ≤ N^total ∧ a*r*H ≤ 2^A ∧
    (((waveIndices x).card*(j*(3*2^j))*(8*A^500) : ℕ):ℝ) ≤ R^3 := by
  filter_upwards [entry77MinorPackActual scale hj hd e,selected] with i pack sel
  intro M R A N x J b β k J₀ G nb nz haux hdv C h z idx S P₀ P₁ W₀ W full X Y V₀ total s H D T r a ρ
  have hS : S.index = M := chainWindowIndex sel haux hdv C h z
  have all := pack S hS idx
  obtain ⟨_,_,_,_,_,hs,hu,hsU,_,hp,_⟩ := id all
  have hb := (planar.stations hs hu hsU).bounds
  exact ⟨hs,hu,hsU,hb.1.le,hb.2.trans (by norm_num),hp.hs,hS,all⟩
#print axioms entry75JinPacking
end Q484.JointCrystal
