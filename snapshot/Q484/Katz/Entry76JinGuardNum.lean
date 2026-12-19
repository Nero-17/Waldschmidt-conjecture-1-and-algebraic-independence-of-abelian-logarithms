import Q484.JointCrystal.Entry75JinPackingRankPriced
import Q484.JointCrystal.Entry75JinAtomicSlots
import Q484.JointCrystal.ManyDyadicNodes
import Q484.SingleCrystal.StreamWideBudget
open Q484.HeightGrid Q484.Crystal Q484.General Q484.SingleCrystal Q484.CompareFull
namespace Q484.JointCrystal
open Q484.Main Q484.Katz Q484.Spectral
open Q484.Corners Q484.Upper Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout Q484.Scales
open Q484.Criterion Q484.MovingCompare Q484.Stopping Real Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

theorem entry76JinGuardNum {κ : Type} [Fintype κ] [DecidableEq κ]
    {j d : ℕ} (hj : 2 ≤ j) (hd : 0 < d) (e : (Fin j → Fin d) ≃ κ)
    {Γ : Type} (planar : PlanarInput Γ)
    {F : ℕ → Set (κ → ℤ)} {pool : ℕ → Finset ℕ} [∀ i, ∀ l : ↥(pool i), Fact l.val.Prime]
    {q deg : ℕ → ℕ} (scale : PaperScale (fun i => sampledIndex (F i) (pool i) (q i)) deg)
    {word : κ} {w : κ → ℂ} {p : ℕ} {n : ℕ → ℕ}
    {power cost α C₀ δ goal : ℝ} {e₀ L₀ : ℕ} (hc : power < cost)
    (ha : 0 < α) (hC : 0 ≤ C₀) (hr : C₀+5 ≤ power) (hp : power+1 ≤ goal)
    (hδ : δ ≤ goal) (he : e₀+1 ≤ L₀)
    {I₀ Jbase ι ξ : Type} [Fintype I₀] [Fintype Jbase] [Fintype (Col ι ξ)]
    (ix : Fin d ≃ Col ι ξ) {nv : ℕ} (hv : Fintype.card (MarkParam I₀ Jbase) + 3*(d+1) ≤ nv)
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
    ∀ (W logCost : ℝ),
    let P := Q484.Scales.precision α M (deg i)
    let B := P*R^C₀
    let tol := (2:ℝ)^(-3*P*R^goal)
    let len := j*(3*2^j)
    let bits₀ := gridBits A ⌊W⌋₊ ⌈logCost⌉₊
    (bits₀:ℝ) ≤ (M:ℝ)*R^power → logCost ≤ (M:ℝ)*R^power →
    ∀ (degree : ℕ) (mass₀ bound₀ B₁ b₁ : ℝ), j*degree ≤ M^e₀ →
      mass₀ ≤ (2:ℝ)^B → (degree:ℝ) ≤ B → bound₀ ≤ (2:ℝ)^B →
      B₁ ≤ (2:ℝ)^B → b₁ ≤ (2:ℝ)^B →
    let size : ℕ := A^100*((total*s+2)*(len*(j*degree)))+1
    let rank := coordinateRank H total N s x ((Fintype.card X:ℝ) / R^10)
    let M₀ := gridM A ⌊W⌋₊
    let T₀ := gridT A ⌈logCost⌉₊
    let bits := total*s
    ∃ (hs : 0 < total*s) (hu : 40 ≤ (A:ℝ)) (hsU : ((total*s:ℕ):ℝ) ≤ A),
    rank ≤ ⌊(Fintype.card X:ℝ)/(2*(A:ℝ)^500)⌋₊ ∧ rank ≤ 2^A ∧
    ∃ t : ℕ, M ≤ t ∧ (t:ℝ) ≤ P*R^power ∧
    (1+(Fintype.card X:ℝ)*(max 1 mass₀)^j)^len * (max 1 (size:ℝ))^(len*(j*degree)) ≤ 2^t ∧
    bound₀ ≤ 2^t ∧ B₁ ≤ 2^t ∧ b₁ + (tol+tol) ≤ 2^t ∧
    tol+tol ≤ (2:ℝ)^(-(P/2*R^δ) -
      (((t:ℝ)+((t*4:ℕ):ℝ))*((bits:ℝ)+1)+bits+t+2+(len:ℝ)+((t:ℝ)+t)*(len:ℝ))) ∧
    3 ≤ t ∧ 2*A+2*M₀+T₀+1 ≤ t ∧ ((waveIndices x).card:ℝ) ≤ 2^t ∧
    (rank:ℝ) ≤ 2^t ∧ (Fintype.card X:ℝ) ≤ 2^t ∧ (Fintype.card Y:ℝ) ≤ 2^t ∧
    ((Fintype.card X:ℝ)^(bits+1) * (2^M₀ + 2 / (2 : ℝ)^bits₀)^2 *
        (((waveIndices x).card:ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * ((2:ℝ)^logCost)) +
          (rank:ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*A+2*M₀+T₀+1) + 2 / (2 : ℝ)^bits₀))^bits ≤
        1 + Real.sqrt (Fintype.card ((Fin 3 → Fin bits → Fin 2) × (Fin 2 → Fin D))) *
          (2:ℝ)^((M:ℝ)*R^cost)) ∧
    bits ≤ A ∧ D ≤ 2^A ∧ log D / log 2 ≤ (A:ℝ) ∧
    0 ≤ (planar.stations hs hu hsU).scale ∧ (planar.stations hs hu hsU).scale ≤ 3 ∧
    Fintype.card (Fin (Fintype.card (Fin a)) × (Fin r × Y)) + Fintype.card (Fin ρ) ≤ 2^(2*A^2) ∧
    (M:ℝ) ≤ P / 2 ∧ size ≤ M^L₀ ∧
    Fintype.card (MarkParam (I₀ ⊕ Option (Col ι ξ)) Jbase) ≤ nv := by
  have hdtop : Tendsto (fun i => (deg i:ℝ)^(2*α)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 2*α)).comp
      (tendsto_natCast_atTop_atTop.comp scale.D_top)
  filter_upwards [entry75JinPackingRankPriced hj hd e planar scale hc ha hC hr hp hδ he selected,
    hdtop.eventually (eventually_ge_atTop 2)] with i pack htwo
  intro M R A N x J b β k J₀' G nb nz haux hdv C h z idx S P₀ P₁ W₀ W full X Y V₀ total s H D T r a ρ
  intro Rows Cols _ _ _ _ rowEquiv f U V hda Wexp logCost P B tol len bits₀ hbits₀ hlog
  intro degree mass₀ bound₀ B₁ b₁ hdeg hmass hdg hbound hB hb size rank M₀ T₀ bits
  obtain ⟨hs,hu,hsU,h1,h2,hsize,t,ht,hle,hop,hbd,hbj,hlg,hgap,h3,h4,h5,h6,h7,h8,h9,
      hbits,hD,hlogD,hpos,hmax,hrows⟩ :=
    pack haux hdv C h z idx rowEquiv f hda Wexp logCost hbits₀ hlog
      degree mass₀ bound₀ B₁ b₁ hdeg hmass hdg hbound hB hb
  have hprec : (M:ℝ) ≤ P / 2 :=
    (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg M))
  exact ⟨hs,hu,hsU,h1,h2,t,ht,hle,hop,hbd,hbj,hlg,hgap,h3,h4,h5,h6,h7,h8,h9,
    hbits,hD,hlogD,hpos,hmax,hrows,hprec,hsize,(jinSlot_count ix).trans_le hv⟩
#print axioms entry76JinGuardNum
end Q484.JointCrystal
