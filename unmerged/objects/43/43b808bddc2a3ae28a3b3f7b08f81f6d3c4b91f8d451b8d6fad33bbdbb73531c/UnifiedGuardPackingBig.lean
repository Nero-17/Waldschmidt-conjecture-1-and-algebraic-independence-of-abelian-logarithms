import Q484.JointCrystal.ManyDyadicBits
import Q484.SignedDirection.UnifiedGuardSizeCost
import Q484.JointCrystal.Entry75JinPackingRank
import Q484.JointCrystal.ManyDyadicNodes
import Q484.SingleCrystal.StreamWideBudget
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

theorem unifiedGuardPackingBig {κ : Type} [Fintype κ] [DecidableEq κ]
    {j d : ℕ} (hj : 2 ≤ j) (hd : 0 < d) (e : (Fin j → Fin d) ≃ κ)
    {Γ : Type} (planar : PlanarInput Γ)
    {F : ℕ → Set (κ → ℤ)} {pool : ℕ → Finset ℕ} [∀ i, ∀ l : ↥(pool i), Fact l.val.Prime]
    {q deg : ℕ → ℕ} (scale : PaperScale (fun i => sampledIndex (F i) (pool i) (q i)) deg)
    {word : κ} {w : κ → ℂ} {p : ℕ} {n : ℕ → ℕ}
    {power cost α C₀ β₀ : ℝ} {e₀ L₀ ext base : ℕ} (hc : power < cost)
    (ha : 0 < α) (hC : 0 ≤ C₀) (hr : C₀+1 ≤ power)
    (hβ : power+2 ≤ β₀) (he : e₀+1 ≤ L₀)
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
    let bits₀ := gridBits A ⌊W⌋₊ ⌈logCost⌉₊
    W ≤ (M:ℝ)*R^C₀ → logCost ≤ (M:ℝ)*R^C₀ →
    ∀ (degree : ℕ), j*degree ≤ M^e₀ →
    let len := j*(3*2^j)
    let size := A^100*((total*s+2)*(len*(j*degree)))+1
    let rank := coordinateRank H total N s x ((Fintype.card X:ℝ) / R^10)
    let M₀ := gridM A ⌊W⌋₊
    let T₀ := gridT A ⌈logCost⌉₊
    let bits := total*s
    ∃ (hs : 0 < total*s) (hu : 40 ≤ (A:ℝ)) (hsU : ((total*s:ℕ):ℝ) ≤ A),
    rank ≤ ⌊(Fintype.card X:ℝ)/(2*(A:ℝ)^500)⌋₊ ∧ rank ≤ 2^A ∧
    size ≤ M^L₀ ∧
    Fintype.card X ≤ 2^(A/2) ∧ bits ≤ A ∧
    W ≤ (M:ℝ)*R^power ∧ logCost ≤ (M:ℝ)*R^power ∧
    (bits₀:ℝ) ≤ (M:ℝ)*R^power ∧ ((max bits₀ M:ℕ):ℝ) ≤ (M:ℝ)*R^power ∧
    ∀ (t : ℕ) (op : ℝ), max bits₀ M ≤ t → (t:ℝ) ≤ P*R^power → 0 ≤ op → op ≤ 2^t →
    let sz := (11:ℝ)*A*t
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
    (M:ℝ) ≤ P/2 ∧ size ≤ M^L₀ ∧
    1 ≤ sz ∧ ((base*(M^j)^ext:ℕ):ℝ) ≤ 2^sz ∧ D ≤ 2^A ∧
    3*(bits:ℝ)+2*A ≤ sz ∧
    (Fintype.card X:ℝ)^(bits+1) * (2^M₀ + 2 / (2:ℝ)^bits₀)^2 *
      (((waveIndices x).card:ℝ) * ((1 + 2 / (2:ℝ)^bits₀) * op) +
        (rank:ℝ) * (1 + 2 / (2:ℝ)^bits₀) * (2^(2*A+2*M₀+T₀+1) + 2 / (2:ℝ)^bits₀))^bits + 1 ≤ 2^sz ∧
    sz + 3*((A^100:ℕ):ℝ)*sz ≤ P/2 * R^(β₀-1) := by
  have htopD := (Real.tendsto_rpow_atTop (show 0 < 2*α by positivity)).comp
    (tendsto_natCast_atTop_atTop.comp scale.D_top)
  filter_upwards [entry75JinPackingRank hj hd e planar scale hc selected,
    entry75JinPacking hj hd e planar scale selected,
    manyDyadicBits scale hj hC hr,
    unifiedGuardSizeCost scale (show 0 < j by omega) ext base α power β₀ hβ,
    scale.m_top.eventually (manyDyadicNodes hj), htopD.eventually (eventually_ge_atTop 2),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)]
      with i small pack dyadic costs nodes hD hR
  intro M R A N x J b β k J₀ G nb nz haux hdv C h z idx S P₀ P₁ W₀ W full X Y V₀ total s H D T r a ρ
  intro Rows Cols _ _ _ _ rowEquiv f U V hda Wexp logCost P bits₀ hw hl degree hdeg len size rank M₀ T₀ bits
  obtain ⟨hw',hlog,hbits₀⟩ := dyadic Wexp logCost hw hl
  obtain ⟨hs,hu,hsU,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ :=
    small haux hdv C h z idx rowEquiv f hda Wexp logCost bits₀ le_rfl hbits₀ hlog
  obtain ⟨_,_,_,_,_,hn,_,_,hdim,_⟩ := pack haux hdv C h z idx
  have hbits : bits ≤ A := Nat.le_of_succ_le hn
  have hsize : size ≤ M^L₀ := nodes hbits hdeg he
  have hm : ((max bits₀ M:ℕ):ℝ) ≤ (M:ℝ)*R^power := by
    rw [Nat.cast_max]
    exact max_le hbits₀ (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Real.one_le_rpow hR (by linarith)))
  refine ⟨hs,hu,hsU,h1,h2,hsize,hdim,hbits,hw',hlog,hbits₀,hm,?_⟩
  intro t op hle htop ho hop sz
  have hlt : bits₀ ≤ t := (le_max_left _ _).trans hle
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hlt
  have ht := h3.trans hlt
  obtain ⟨hsz,hfk,hbt,hcost⟩ := costs bits t hn ((le_max_right _ _).trans hle) htop
  refine ⟨ht,h4.trans hlt,h5.trans hpow,h6.trans hpow,h7.trans hpow,h8.trans hpow,
    h9,h10,h11,h12,h13,h14,h15,?_,hsize,hsz,hfk,h11,hbt,?_,hcost⟩
  · change 2 ≤ (deg i:ℝ)^(2*α) at hD
    change (M:ℝ) ≤ (M:ℝ)*(deg i:ℝ)^(2*α)/2
    linarith [mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α:=ℝ) M)]
  · exact unifiedGuardSize bits (Fintype.card X) (waveIndices x).card rank M₀ T₀ bits₀ t A op
      hn ht (h4.trans hlt) (h5.trans hpow) (h6.trans hpow) (h7.trans hpow) ho hop
#print axioms unifiedGuardPackingBig
end Q484.JointCrystal
