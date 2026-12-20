import Q484.JointCrystal.Entry75JinPacking
import Q484.JointCrystal.Entry75JinDigits
import Q484.SingleCrystal.StreamPrincipalChoice
import Q484.SingleCrystal.StreamPrincipalHeight
open Q484.SingleCrystal Q484.CompareFull
namespace Q484.JointCrystal
open Q484.Main Q484.Katz Q484.Spectral
open Q484.Corners Q484.Upper Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout Q484.Scales
open Q484.Criterion Q484.MovingCompare Q484.Stopping Real Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

theorem entry75JinPackingRank {κ : Type} [Fintype κ] [DecidableEq κ]
    {j d : ℕ} (hj : 2 ≤ j) (hd : 0 < d) (e : (Fin j → Fin d) ≃ κ)
    {Γ : Type} (planar : PlanarInput Γ)
    {F : ℕ → Set (κ → ℤ)} {pool : ℕ → Finset ℕ} [∀ i, ∀ l : ↥(pool i), Fact l.val.Prime]
    {q deg : ℕ → ℕ} (scale : PaperScale (fun i => sampledIndex (F i) (pool i) (q i)) deg)
    {word : κ} {w : κ → ℂ} {p : ℕ} {n : ℕ → ℕ}
    {power cost : ℝ} (hc : power < cost)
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
    ∀ {Rows Cols : Type} [Fintype Rows] [DecidableEq Rows] [Fintype Cols] [DecidableEq Cols]
      (rowEquiv : X ≃ Fin H × Rows) (f : (Fin total → Fin N) ↪ Cols)
      {U : Matrix Rows Cols ℂ} {V : Matrix Cols Rows ℂ}, V * U = 1 →
    ∀ (W logCost : ℝ) (t : ℕ), gridBits A ⌊W⌋₊ ⌈logCost⌉₊ ≤ t →
      (t:ℝ) ≤ (M:ℝ)*R^power → logCost ≤ (M:ℝ)*R^power →
    let rank := coordinateRank H total N s x ((Fintype.card X:ℝ) / R^10)
    let bits₀ := gridBits A ⌊W⌋₊ ⌈logCost⌉₊
    let M₀ := gridM A ⌊W⌋₊
    let T₀ := gridT A ⌈logCost⌉₊
    let bits := total*s
    ∃ (hs : 0 < total*s) (hu : 40 ≤ (A:ℝ)) (hsU : ((total*s:ℕ):ℝ) ≤ A),
    rank ≤ ⌊(Fintype.card X:ℝ)/(2*(A:ℝ)^500)⌋₊ ∧ rank ≤ 2^A ∧
    3 ≤ t ∧ 2*A+2*M₀+T₀+1 ≤ t ∧ ((waveIndices x).card:ℝ) ≤ 2^t ∧
    (rank:ℝ) ≤ 2^t ∧ (Fintype.card X:ℝ) ≤ 2^t ∧ (Fintype.card Y:ℝ) ≤ 2^t ∧
    ((Fintype.card X:ℝ)^(bits+1) * (2^M₀ + 2 / (2 : ℝ)^bits₀)^2 *
        (((waveIndices x).card:ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * ((2:ℝ)^logCost)) +
          (rank:ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*A+2*M₀+T₀+1) + 2 / (2 : ℝ)^bits₀))^bits ≤
        1 + Real.sqrt (Fintype.card ((Fin 3 → Fin bits → Fin 2) × (Fin 2 → Fin D))) *
          (2:ℝ)^((M:ℝ)*R^cost)) ∧
    bits ≤ A ∧ D ≤ 2^A ∧ log D / log 2 ≤ (A:ℝ) ∧
    0 ≤ (planar.stations hs hu hsU).scale ∧ (planar.stations hs hu hsU).scale ≤ 3 ∧
    Fintype.card (Fin (Fintype.card (Fin a)) × (Fin r × Y)) + Fintype.card (Fin ρ) ≤ 2^(2*A^2) := by
  filter_upwards [entry75JinPacking hj hd e planar scale selected,
    entry75JinCost scale (show 0 < j by omega),streamPrincipalChoice scale hj,
    streamPrincipalHeight scale j hc] with i pack bound choice height
  intro M R A N x J b β k J₀ G nb nz haux hdv C h z idx S P₀ P₁ W₀ W full X Y V₀ total s H D T r a ρ
  intro Rows Cols _ _ _ _ rowEquiv f U V hda Wexp logCost t ht htop hlog rank bits₀ M₀ T₀ bits
  obtain ⟨hs,hu,hsU,hlo,hhi,hn,_,_,hdim,_,hH,hm,_,_,_,hwidth,_,_,hw,hl,hrows,hY,_⟩ :=
    pack haux hdv C h z idx
  obtain ⟨hr,hru⟩ := bound rowEquiv f hda hH hm hdim
  obtain ⟨ht₀,hexpt,hwave,hrank,hxd,hjd⟩ :=
    choice rowEquiv f hda hH hm hdim ⌊Wexp⌋₊ ⌈logCost⌉₊ (Fintype.card Y) t hY ht
  exact ⟨hs,hu,hsU,hr,hru,ht₀,hexpt,hwave,hrank,hxd,hjd,
    height bits D (Fintype.card X) (waveIndices x).card rank M₀ T₀ bits₀ t logCost
      hwidth hn ht₀ htop hexpt hwave hrank hxd hlog,
    Nat.le_of_succ_le hn,hw,hl,hlo,hhi,hrows⟩
#print axioms entry75JinPackingRank
end Q484.JointCrystal
