import Q484.Compression.PhysicalBoxPacking
import Q484.MovingCompare.Packing
namespace Q484.Criterion
open Q484.Tensor Q484.Smooth Q484.Scales Q484.Stopping Q484.Compression
open Q484.MovingCompare Q484.Upper Real Filter
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option synthInstance.maxSize 8192
set_option exponentiation.threshold 1100


theorem dyadic_box_packing {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    ∀ᶠ j in atTop,
    let m := seq j
    let B := ⌈(X m)^3⌉₊
    let N := m^k
    let U := auxU k m
    let V := U*((waveIndices (gridY m)).card+1)
    let s := gridS k m
    let J₀ := m * ⌈smoothR m⌉₊^(k+65)
    let P := ↥((fullSelectionIndices (Fin k) (Fin B × Fin d))ᶜ)
    let full := collapsedFull P (Fin k → Fin B)
    let total := d^k*full.card
    let slots := k*(B*d)
    ∀ [NeZero N] [Nonempty (Fin B)],
    let W₀ := (Fin k × Fin B → JetIndex d J₀)
    let Y := JetIndex (fullᶜ).card (jetOrder m) × (((P → ZMod N) × W₀) × (Fin slots → Fin N))
    let H := Fintype.card Y
    let D := Fintype.card (sliceData H total N s)
    let T := log D + log H + 1 + 7*log 2 + 600*log U
    let r := ⌈exp T⌉₊
    let a := uniformActive (N^total) r V
    0 < H → N^total * H ≤ 2^(U/2) →
    0 < r ∧ (r:ℝ) ≤ 2*exp T ∧ exp T ≤ (deg j:ℝ)^(((1/2:ℝ)/4)*full.card) ∧
    r*V^1000 ≤ N^total ∧ a*r*H ≤ 2^U ∧
    0 < total*s ∧ 40 ≤ (U:ℝ) ∧ ((total*s:ℕ):ℝ) ≤ U ∧ 0 < D ∧
    Packing (total*s) D U a r H ⌊(a:ℝ)*r*H*((U:ℝ)^500)⁻¹⌋₊ ∧
    1024 ≤ U := by
  have hk' : 0 < k := by omega
  have hb : 0 < d^k := by positivity
  filter_upwards [physical_box_packing scale hk hd,
    node_coordinates scale hk' hb (a := 1) (C := 1) (E := 1) (T₀ := 3)
      zero_lt_one le_rfl (by norm_num) le_rfl, node_floor scale hk',
    ((U_top hk').comp scale.m_top).eventually (eventually_ge_atTop 1024)] with j pack coords floor hU
  intro m B N U V s J₀ P full total slots nz nb W₀ Y H D T r a hH hx
  have hu' : 1024 ≤ U := hU
  obtain ⟨hr,hrT,hT,hsize,ha⟩ := pack hH hx
  have htotal : total = d^k*B^k := by
    simp only [total,full,collapsedFull,Finset.card_map,Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
  obtain ⟨_,_,_,_,hs,hpos,_⟩ := coords
  change d^k*B^k*s+1 ≤ U at hs
  change 0 < d^k*B^k*s at hpos
  have hu : 1 ≤ U := (Nat.succ_le_succ (Nat.zero_le _)).trans hs
  have hq : 0 < N / 2^s := by
    have h := floor 1 hu
    change 2^s*1*2*U^300 ≤ 2^s*(N/2^s) at h
    exact Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at h; exact (not_lt.mpr h) (by positivity))
  have hD : 0 < D := by
    simp only [D, sliceData, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact Nat.mul_pos hH (pow_pos hq _)
  have hspos : 0 < s := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hpos; exact lt_irrefl _ hpos)
  have htU : d^k*B^k ≤ U := (Nat.le_mul_of_pos_right _ hspos).trans (Nat.le_of_succ_le hs)
  rw [← htotal] at hs hpos htU
  have haux : T ≤ log r := by
    rw [← Real.log_exp T]
    exact Real.log_le_log (Real.exp_pos T) (Nat.le_ceil _)
  have data : Fin D ≃ sliceData H total N s := (Fintype.equivFin _).symm
  have hv : U ≤ V := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  obtain ⟨hap,hcap,_,_,vol,gain⟩ := uniform_dimensions data hD (by omega : 2 ≤ U) hv hr hH
    rfl rfl hx hsize (floor total htU) haux
  exact ⟨hr,hrT,hT,hsize,ha,hpos,by exact_mod_cast (show 40 ≤ U by omega),
    by exact_mod_cast (Nat.le_of_succ_le hs),hD,
    ⟨hap,hr,hH,hs,hcap,vol,gain,Nat.floor_le (by positivity)⟩,hu'⟩

#print axioms dyadic_box_packing
end Q484.Criterion
