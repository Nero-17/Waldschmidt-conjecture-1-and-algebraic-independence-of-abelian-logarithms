import Q484.SignedFull.UniformStationPrice
import Q484.Upper.BoxDimension
import Q484.MovingCompare.ActiveCard
import Q484.TraceNext.DimensionOuter
import Q484.SignedFull.ActualDirection
import Q484.SignedFull.ActualStationPrice
import Q484.SignedFull.ActualMatrixOuter
import Q484.SignedFull.ActualMatrixSizes
namespace Q484.TraceNext
open Q484.Upper Q484.Corners Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open Q484.Tensor Q484.Scales Q484.General Q484.TraceFull Q484.ExtensionsFull Filter Asymptotics
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 26000000
set_option maxRecDepth 16384
set_option quotPrecheck false

open Q484.MovingCompare

open Q484.CompareFull Q484.Quant Q484.Spectral

theorem uniformDirectedBound {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k₁ d : ℕ} (hk : 2 ≤ k₁) (hdim₀ : 0 < d) {η E z C₁ c : ℝ}
    (ha₀ : 0 < exponent d k₁) (hη : 0 < η) (hz : 21 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E)
    (hC : 0 ≤ C₁) (hc : 0 < c) :
    ∀ᶠ i in atTop,
    ∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
      [Algebra F K] [IsScalarTower ℚ F K] (τ : K →ₐ[ℚ] ℂ) (γ : K ≃ₐ[F] K),
    let m := seq i
    let R₁ := smoothR m
    let R₀ := 2*R₁
    let R := ⌈R₀⌉₊
    let α := Fin k₁
    let a₀ := exponent d k₁
    let n := d^k₁
    let J := ⌈(m:ℝ)*R₁^20⌉₊
    let J₀ := jetOrder m
    let count := ⌈(X m)^3⌉₊
    let β := Fin count
    let k := k₁*(count*d)
    let N := m^k₁
    let D₁ := ⌊deg i⌋₊
    ∀ {Ξ G : Type} [Nonempty β]
    [Group G] [Fintype G] [DecidableEq G]
    [NeZero N] (S : AddSubgroup ((α → Fin d) → ZMod N))
    (s : Ξ → ℤ) (target : Option ℝ),
    let P := (m:ℝ)*(deg i)^(2*a₀)
    let Q := target.elim (m:ℝ) (fun _ => P)
    let x := target.elim ((2:ℝ)^(-2*P)) (fun t => (2:ℝ)^(-(P*R₁^(max (E+3) t + 2 + 1))))
    let y := (2:ℝ)^(-2*(m:ℝ)^3)
    let z' := target.elim ((2:ℝ)^(-P*R₁)) (fun _ => x)
    let δ := x+y
    let bound := (2:ℝ)^(Q*R₁^E)
    let noise := bound*δ+z'
    let tol := noise/2
    let W₀ := (α × β → JetIndex d J₀)
    let S₁ := allSelections α (β × Fin d)
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    let I₁ := (Fin k → Fin N)
    let Y₁ := Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))
    let T₁ := RetainedBox F₁ m J
    let I₂ := (α × β → JetIndex d J₀ × G)
    let Ω₂ := T₁ × Y₁ × I₂
    let X := Y₁ × ((T₁ × (α × β → G)) × W₀)
    ∀ (Z : Ξ → Matrix X X K)
    (hindex : S.index = m)
    (p : ((P₁ → ZMod N) × W₀) × I₁) (j₀ : ↥F₁)
    (shift : Ξ → Prop) (reg : Ξ → α × β)
    (M₀ D' : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D' t * M₀ t = 1) (h : (α → Fin d) → ℂ) (H : ℝ)
    (W : Submodule ℚ ((α → Fin d) → ℚ)) (hw : satisfies S (deg i) η W)
    (hdist : Metric.infDist (WithLp.toLp 2 (globalFullTransform M₀ h))
      (complexSpace W : Set (EuclideanSpace ℂ (α → Fin d))) ≤ x)
    (htarget : ∀ g, ‖globalFullTransform M₀ h g‖ + δ ≤ H)
    (hsmall : H ≤ 2^m)
    (e : Fin k ≃ α × β × Fin d) (hJ₀ : 0 < J₀) (B : ℕ) (hB : 1 ≤ B)
    (hP : ((N:ℝ)*J₀)^Fintype.card α ≤ (2:ℝ)^(R₀^z))
    (hR : 2 ≤ R) (hJ : 0 < J) (hd : 0 < (F₁ᶜ).card)
    (budget : R ^ 18 * ((F₁ᶜ).card * (Fintype.card β ^ Fintype.card α * m)) ≤ J)
    (qG : α × β → G → Fin d → ZMod N) (hqG : ∀ r, Function.Bijective (qG r))
    (χ : α × β → G → G →* ℂˣ) (hχ : ∀ r, Function.Injective (χ r))
    (hsize₀ : 4*R^3*Fintype.card (α × β)*d*(J+(F₁).card*(m-1)) ≤ J₀)
    {b₁ H₁ v a : ℝ} (hb₁ : 1 ≤ b₁) (hM : ∀ t i j, ‖M₀ t i j‖ ≤ b₁)
    (hD : ∀ t i j, ‖D' t i j‖ ≤ b₁) (hH₁ : 0 ≤ H₁)
    (hr₁ : 1 + d * (b₁ * (N + (N : ℝ) * J₀)) ≤ Real.exp H₁)
    (hv₁ : (Fintype.card Ω₂:ℝ) *
      (Real.exp (J₀ * H₁) ^ Fintype.card (α × β) * globalProperEntryBound α β d m J b₁) ≤ v)
    (ha₁ : (Fintype.card Ω₂:ℝ) *
      (globalProperEntryBound α β d m J b₁ * simplexLoss d J₀ b₁ ^ Fintype.card (α × β)) ≤ a)
    (hR₀ : 12 ≤ R₀) (hv₀ : 0 ≤ v) (hb : 0 ≤ (cornerEntryBound α β (Fin d) m J ((N:ℝ)*J₀) H)) (ha : 0 ≤ a)
    (hX : (Fintype.card X : ℝ) ≤ 2^((m:ℝ)*R₀^z))
    (uv : v ≤ 2^((m:ℝ)*R₀^z)) (ub : (cornerEntryBound α β (Fin d) m J ((N:ℝ)*J₀) H) ≤ 2^((m:ℝ)*R₀^z)) (ua : a ≤ 2^((m:ℝ)*R₀^z))
    (hs : (Fintype.card (P₁ ⊕ (α → β)) : ℝ) ≤ 2^(R₀^z))
    (hκ : (Fintype.card ↥S₁ : ℝ) ≤ 2^(R₀^z))
    (hH : 1 ≤ H) (hH' : H ≤ 2^(R₀^z))
    (hj : (J:ℝ) ≤ m*R₀^z) (hf : ((F₁).card:ℝ) ≤ R₀^z)

    (hB' : ((B^Fintype.card α:ℕ):ℝ) ≤ 2^(R₀^z))
    (enum : Fin n ≃ (α → Fin d))
    (hside : (B:ℝ) ≤ (m:ℝ)*(D₁:ℝ)^(2*a₀)*R₀^C₁)
    (hpoly : (m:ℝ)*R₀^z ≤ ((m^3:ℕ):ℝ))
    (l₀ : Ξ) (hsign : ∀ l, (s l).natAbs ≤ 1)
    (ht : 12 ≤ R₀^z)
    {Cell : Type} (cell : α × β → JetIndex d J₀ × G → Cell)
    (mat : Ξ → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ)
    (hdiam : ∀ r p q, cell r p = cell r q → ∀ j,
      (singleFreq (qG r) p j - singleFreq (qG r) q j).natAbs ≤ B)
    (hcell : ∀ l i j, mat l i j ≠ 0 → cell (reg l) i = cell (reg l) j)
    (hmat : (m:ℝ) ≤ P ∧ ∀ l i j, ‖mat l i j‖ ≤ 2^(P*R₀^z))
    (left : ∀ l, shift l →
      let U := simplexSampleU (RingHom.id ℂ) (χ (reg l)) J₀ (M₀ (reg l).1) (qG (reg l))
      let V := simplexSampleD (RingHom.id ℂ) (χ (reg l)) J₀ (D' (reg l).1) (qG (reg l))
      ∃ Z₀ L E₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (Z l).map (orbitEmbedding τ γ) = originalShift T₁ Y₁ (reg l) Z₀ ∧
      Z₀ - U * mat l * V = L + E₀ ∧
      2 * R^3 * L.rank ≤ Fintype.card (JetIndex d J₀ × G) ∧ ∀ i j, ‖E₀ i j‖ ≤ tol)
    (right : ∀ l, ¬ shift l →
      let E := expandMatrix (fullSelectionIndices α (β × Fin d)) (fullDirectionMatrix β h)
      (Z l).map (orbitEmbedding τ γ) = globalBlocks (fun x : Y₁ => globalJet F₁ m J J₀
        (fun i j => (s l : ℂ) * E i j) χ (ZMod.stdAddChar (1 : ZMod N) ^ s l) qG x.val)),
    let H₀ := Fintype.card (JetIndex (F₁ᶜ).card J × (((P₁ → ZMod N) × W₀) × I₁))
    let total := n*F₁.card
    let steps := gridS k₁ m
    ∀ {n' s' : ℕ} (t : ℝ) (digits : Fin (n'*s') × Bool → ℤ → List Ξ),
    orbitGoal τ γ t digits (stationPrice R₁ ((2:ℝ)^(P*R₁^(3*(2*z)+1)))
      (fun H' _ _ _ ca ci ch U V size err => ch = H' ∧ 0 ≤ U ∧ U = V ∧ U ≤ (2:ℝ)^((m:ℝ)^10) ∧
        size = max 1 ((2:ℝ)^(P*R₀^(2*(z+1)+1))) + noise ∧ err = noise ∧
        ∃ (w c₀ b : ℕ) (v : Fin w → Fin n → ℤ),
          let q := sideMultiplier (fun j => ‖v j‖) D₁ (2*a₀*k₁) η
          0 < w ∧ w ≤ n ∧ 0 < b ∧ b ≤ m ∧ c₀*N^w*b = N^n ∧
          (∀ j, v j ≠ 0) ∧
          (D₁:ℝ)^(η+2*a₀*k₁*(w:ℝ)) * (∏ j, ‖v j‖) ≤ (b:ℝ) ∧
          ca = (c₀*N^w*(∏ j, q j))^F₁.card ∧ ci = (tileRows b (∏ j, q j))^F₁.card))
      X Z H₀ total N steps := by
  have hz₀ : 0 < z := by linarith
  have scal := floor_scale hm hdeg hr hlg
  filter_upwards [actualDirection hm hdeg hr hlg (by omega : 0 < k₁) ha₀ hη hz₀ hE,
    uniformStationPrice scal k₁ (d^k₁) hη (2*C₁) c (2*z) (by positivity),
    outer_dimensions scal hk hdim₀,actualMatrixOuter scal hk hdim₀ (2*z) (by linarith),
    actualMatrixSizes scal k₁ d (exponent d k₁) (2*C₁) c (2*z) hc (by linarith),
    hm.eventually (eventually_ge_atTop 4), (smooth_top.comp hm).eventually (eventually_ge_atTop 2), scal.precision_square 0 1, (scal.U_R k₁ 1 (by norm_num : (0:ℝ) < 1)).def (by norm_num : (0:ℝ) < 1)]
    with i dir price dim outer sizes hm₀ hrad hsq hsmallU
  intro K F _ _ _ _ _ _ τ γ m R₁ R₀ R α a₀ n J J₀ count β k N D₁ Ξ G _ _ _ _ _ S s target
    P Q x y z' δ bound noise tol W₀ S₁ P₁ F₁ I₁ Y₁ T₁ I₂ Ω₂ X Z hindex p j₀ shift reg M₀ D' hDM h H
    W hw hdist htarget hsmall e hJ₀ B hB hP hR hJ hd budget qG hqG χ hχ hsize₀ b₁ H₁ v a hb₁ hM hD hH₁
    hr₁ hv₁ ha₁ hR₀ hv₀ hb ha hX uv ub ua hs hκ hH hH' hj hf hB' enum hside hpoly l₀ hsign ht
    Cell cell mat hdiam hcell hmat left right H₀ total steps n' s' t digits
  obtain ⟨hδ,htol,hscale,hnoise,_,w,A,D₀,hw₀,width,_,hsplit,hfreq,hv,hvol,c₀,⟨cosets⟩,hidentity,hcard,hbm,haux,hsize,hbudget,
    a₁,hq₀,hne,he,u,M,hwidth,hlimit,hcost⟩ := dir S enum target F₁ M₀ h H rfl hindex hw hdist htarget hsmall
  let q := sideMultiplier (fun j => ‖fun t => A (enum t) j‖) D₁ (2*a₀*k₁) η
  letI : ∀ j, NeZero (N*q j) := hne
  have hRpos : 0 < R₁ := smoothR_pos m
  have hmid : ∀ a : ℝ, 0 ≤ a → R₀^a ≤ R₁^(2*a) := by
    intro a ha
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast_mul hRpos.le]
    change (2*R₁)^a ≤ (R₁^2)^a
    exact Real.rpow_le_rpow (by positivity) (by nlinarith [show 2 ≤ R₁ from hrad]) ha
  have hrad' : 1 ≤ R₁ := by linarith [show 2 ≤ R₁ from hrad]
  have hz' : R₁^z ≤ R₁^(2*z) := Real.rpow_le_rpow_of_exponent_le hrad' (by linarith)
  obtain ⟨hpos,_,_,htotal,hlog,hdim⟩ := dim S qG hindex hqG
  obtain ⟨hW,hf',hg,hk',hJ'⟩ := outer hpos htotal hlog sizes.2.1
  obtain ⟨q₀,ne,w₀,err,lengths,widths,proper,hq,hoff,hΔ,hU,hV,hP₀,hp,hscalar,hp',hL₀,hε,hua,hub,herr,hleft,finish⟩ :=
    singleOrbitBoxes (q := q) (Pwide := P) S A s τ γ Z D₀ hsplit hindex hfreq cosets hq₀ a₁
      (fun _ => u) M hwidth ((2:ℝ)^(-(m:ℝ)^4)) (by positivity) ((2:ℝ)^(m^4)) (one_le_pow₀ (by norm_num))
      hlimit (⟨(fun _ => cosets 0),p⟩) j₀ shift reg (fun _ => rfl) M₀ D' hDM h H δ hcost htarget hδ e hJ₀ B hB hP
      R hR hJ hd budget qG hqG χ hχ hdim₀ hsize₀ hb₁ hM hD hH₁ hr₁ hv₁ ha₁ hR₀ hz₀.le hv₀ hb ha hX uv ub ua
      hs hκ hH hH' hj hf hB' enum (Fintype.card_fin k₁) a₀ C₁ η z rfl hside hm₀ hpoly le_rfl he
      l₀ hsign (Nat.le_ceil _) ht tol htol hscale cell mat hdiam hcell hmat left hvol right
  letI := ne
  have hU' (j) := (hU j).trans (mul_le_mul_of_nonneg_left (hmid C₁ hC) (by positivity))
  obtain ⟨hB₀,hN⟩ := sizes.2.2 lengths hU'
  have hfull : F₁.card ≤ auxU k₁ m := le_trans
    (Nat.le_mul_of_pos_left _ (pow_pos hdim₀ k₁)) htotal
  simp only [precision, mul_zero, Real.rpow_zero, mul_one, Real.rpow_one] at hsq
  simp only [Real.rpow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg
    (Nat.cast_nonneg (α := ℝ) (auxU k₁ (seq i))), abs_of_pos (smoothR_pos _)] at hsmallU
  have hmpos : 0 < m := by change 4 ≤ m at hm₀; omega
  have hsmallF : F₁.card ≤ m := by
    apply (Nat.cast_le (α := ℝ)).mp
    refine ((Nat.cast_le.mpr hfull).trans hsmallU).trans ?_
    exact le_of_mul_le_mul_left (by simpa only [sq] using hsq) (Nat.cast_pos.mpr hmpos)
  have hxpos : 0 < Fintype.card X := by
    rw [hdim]
    exact Nat.mul_pos hpos (pow_pos (NeZero.pos N) _)
  have hxsmall : Fintype.card X ≤ 2^(m^4) := by
    have hh := hX.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpoly)
    rw [Real.rpow_natCast] at hh
    exact (show Fintype.card X ≤ 2^(m^3) by exact_mod_cast hh).trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right hmpos (by decide : 3 ≤ 4)))
  have hu₀ := boxBoundPoly w₀ hm₀ (le_self_pow₀ hmpos (by decide)) hsmallF
    (by norm_num : (10:ℝ) ≤ ((10:ℕ):ℝ)) hL₀ hε hua hub hxpos hxsmall
  rw [Real.rpow_natCast] at hu₀
  have hPpos : 0 ≤ P := (Nat.cast_nonneg m).trans hmat.1
  refine price τ γ w hw₀ width _ Ξ X (Fin c₀) ↥S₁ ((P₁ → ZMod N) × W₀) k m J _ N F₁ q₀ w₀ lengths widths
    (2*a₀) (fun j t => A (enum t) j) hoff hΔ rfl hq hU' sizes.1 hV haux hfull hsize hv
    (mul_nonneg (by norm_num) ha₀.le) hbudget proper hP₀ hp hscalar ?_ hW sizes.2.1 hB₀ hN ?_ hf' hg hk' hJ'
    P hmat.1 ?_ Z n' s' t digits err ?_ _ H₀ total N steps hdim ?_
  · exact hcard.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hz')
  · exact hp'.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hmid z hz₀.le))
  · intro l L hL j k
    exact (hleft l L hL j k).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (hmid z hz₀.le) hPpos))
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by unfold R₀; linarith) 3)
      (Nat.cast_nonneg err)).trans herr
  · intro C hM'
    obtain ⟨v',hca,hci,hh,hu,hv',hsz,he',hmat',hr',hc'⟩ := finish n' s' t digits C hM'
    refine ⟨v',⟨hh,(le_max_left _ _).trans hu.ge,hu.trans hv'.symm,
      hu.le.trans (max_le (by positivity) hu₀),?_,he'.trans hnoise,?_⟩,hmat',hr',hc'⟩
    · exact hsz.trans (congrArg (fun r => max 1 ((2:ℝ)^(P*R₀^(2*(z+1)+1))) + r) hnoise)
    · let b := (S ⊔ (ColumnMap N A).range).index
      refine ⟨w,c₀,b,(fun j t => A (enum t) j),hw₀,width,hvol,hbm,hidentity,hv,hbudget,?_,?_⟩
      · have ha₀' := (active_card (N := N) (D := Fin c₀) F₁ rfl q₀ b).1
        rw [Fintype.card_prod, mul_comm, Nat.card_eq_fintype_card, Fintype.card_fin] at ha₀'
        refine hca.trans ?_
        rw [Fintype.card_prod, ha₀']; exact congrArg (fun q : Fin w → ℕ => (c₀*N^w*(∏ j, q j))^F₁.card) hq
      · refine hci.trans ?_
        rw [coordinate_card_I]; exact congrArg (fun q : Fin w → ℕ => (tileRows b (∏ j, q j))^F₁.card) hq

#print axioms uniformDirectedBound
end Q484.TraceNext



