import Q484.SingleCrystal.ChainManyLaurentFamily
import Q484.SingleCrystal.ChainManyChartBudget
import Q484.HeightComplex.FamilyDegree
import Q484.HeightComplex.FamilyLaurentBudget
import Q484.HeightComplex.LaurentU
import Q484.HeightComplex.FamilyPointBudget
import Q484.HeightComplex.PrincipalMode

namespace Q484.Height
open ComplexFactor MarkedProjection Q484.Scales Q484.CompareFull Filter MvPolynomial
open Q484.QuantTheta Q484.Mixed Q484.Main Q484.Arch Q484.Readout Q484.FourierCut Q484.ChartPhysical Q484.Smooth
set_option maxHeartbeats 5100000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
variable {I : Type} [Fintype I] {K : I → Type} [∀ i, Fintype (K i)] {n : ℕ}

theorem hpManyDyadicFamily (E : I → EllipticChart K) (e : AnalyticIndex K ≃ Fin n)
    (P₀ : Matrix (Fin n) (Fin n) ℂ) (s : Fin n → Bool)
    (hP : IsUnit P₀.det) (htor : modeTorColumns P₀ e)
    (periods : I → FW.Periods) (S : I → Finset ℂ)
    (fw : ∀ i, FW.OneVariable (periods i) (S i)) (hadd : ∀ i, FW.Addition (periods i) (E i) i (S i))
    (p v b : ℕ) (hv : 1 ≤ v) (hb : v+3 ≤ b)
    (cost : I → ℝ) (hcost : ∀ i, 0 ≤ cost i) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let r := (R^v)⁻¹
    let A := periodForms e P₀ s
    ∀ (ι F : Type) [Field F] [NumberField F] (ρ : F →+* ℂ) (ii : F), ρ ii = Complex.I →
    ∀ (w : ι → BoundedFrequency n m) (X : Set (Fin n → ℂ)) (W : ℝ),
    1 ≤ W → W ≤ (m:ℝ)^p →
    (∀ i (u : BoundedFrequency n m), FW.Hyp (periods i) (S i)
      (FW.factor (E i) i (modeA P₀ u e i) (modeB P₀ u e i) (modeH u e i)) r
      (Real.exp (cost i * m/r))) →
    (∀ x ∈ X, A.manySafe E x) →
    (∀ i, ∀ x ∈ X, FW.away (periods i) (S i) (4*r) (A.z i x)) →
    (∀ x : X, ∀ j, ‖A.manyChart E x j‖ ≤ W) →
    (∀ x ∈ X, ‖A.x x‖ ≤ R^v ∧ ∀ i, ‖A.t i x - (E i).ζ (A.z i x)‖ ≤ R^v) →
    ∃ (Q : ι → MvPolynomial (Unit × P K) F) (D bits : ℕ) (G : ℝ),
    0 ≤ G ∧ (∀ u, (Q u).totalDegree ≤ D) ∧
    (∀ u j, ∃ a c : ℤ, (2:F)^bits * (Q u).coeff j = (a:F) + (c:F)*ii) ∧
    (∀ (ψ : F →+* ℂ) u j, ‖ψ ((Q u).coeff j)‖ ≤ Real.exp G) ∧
    (D:ℝ) ≤ (m:ℝ)*R^(b+7) ∧ G + bits * Real.log 2 ≤ (m:ℝ)*R^(b+7) ∧
    ∀ u x, x ∈ X → ‖eval (A.manyChart E x) (MvPolynomial.map ρ (Q u)) -
      Complex.exp (sourceModeLinear (w u) x)‖ ≤ (1/2 : ℝ)^⌈(m:ℝ)*R^b⌉₊ := by
  obtain ⟨C₁,r₀,d₀,a,h₀,hh,hf⟩ := hpManyLaurentFamily E e P₀ s hP htor periods S fw hadd
  let N := Fintype.card (Unit × P K)
  let c := familyDegreeCost K d₀
  let C := max (max 0 (modeLinearCost P₀ (fun i => (E i).q i))) (max (modeToricCount K : ℝ)
    (∑ i, (C₁ i + cost i)))
  have hC : 0 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCL : modeLinearCost P₀ (fun i => (E i).q i) ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCT : (modeToricCount K : ℝ) ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCi (i : I) : C₁ i + cost i ≤ C :=
    (Finset.single_le_sum (f := fun l => C₁ l + cost l)
      (fun l _ => add_nonneg (zero_le_one.trans (hh l).1) (hcost l)) (Finset.mem_univ i)).trans
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have hr₀ : ∀ᶠ m : ℕ in atTop, ∀ i, (smoothR m ^ v)⁻¹ ≤ r₀ i := by
    apply eventually_all.mpr
    intro i
    filter_upwards [smooth_top.eventually (eventually_ge_atTop 1),
      smooth_top.eventually (eventually_ge_atTop (r₀ i)⁻¹)] with m hR hr
    exact (inv_le_comm₀ (by positivity) (hh i).2.1).mpr
      (hr.trans (by simpa only [pow_one] using pow_le_pow_right₀ hR hv))
  filter_upwards [hr₀, family_chart_eventually b p c N,
    family_laurent_eventually b N S d₀ a h₀ C, hpLaurentU (Fintype.card I) p v b C hC hb,
    smooth_top.eventually (eventually_ge_atTop 4),
    smooth_top.eventually (eventually_ge_atTop (2*(c:ℝ))), Q484.PositiveSection.letterLogSmooth,
    eventually_ge_atTop 1] with m hr hchart hl hu hR hRc hlog hm
  intro R r A ι F inst nf ρ ii hi w X W hW hWp hmode hs haw hval hsize
  let M := ⌈(m:ℝ)*R^(b+2)⌉₊
  let L := ⌊(m:ℝ)*R^b⌋₊
  let U := (2:ℝ)^(L-1)
  let B := fun i => Real.exp (cost i * m/r)
  have hR1 : 1 ≤ R := by unfold R; linarith
  have hrp : 0 < r := by unfold r; positivity
  have hmp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmM : m ≤ M := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR1)).trans (Nat.le_ceil _)
  obtain ⟨_,hM,hw,hd₀,hc,hl',hlarge⟩ := hchart (c*M) W le_rfl hWp
  obtain ⟨hU,hn,hu',hT,hCE,hE,hL⟩ := hu (r := r) le_rfl hW hWp
  obtain ⟨hd,hdeg⟩ := familyDegree d₀ e M hM hmM
  have hB (i : I) : 1 ≤ B i := Real.one_le_exp (div_nonneg
    (mul_nonneg (hcost i) (by positivity)) hrp.le)
  have hbound (i : I) : C₁ i * B i ≤ U := by
    have h₁ := (hh i).1
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show cost i ≤ C by linarith [hCi i]) (Nat.cast_nonneg m)) hrp.le))
      (zero_le_one.trans h₁)).trans (hCE _ (by linarith [hCi i,hcost i]))
  have hUE : U ≤ (2:ℝ)^((m:ℝ)*R^b) := by
    unfold U
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((Nat.cast_le.mpr (Nat.sub_le L 1)).trans (Nat.floor_le (by positivity)))
  have hbudget (u : ι) (x : X) := hpManyChartBudget E A e P₀ (flipFrequency s (w u)) x
    hCL hCT hW (hval x) (hsize x x.property).1 (hsize x x.property).2 hL hE
  have H := hf ι F ρ ii hi m w X M ((M+1)*∑ i, d₀ i) (c*M) (max p (max c 3))
    ⌈(m:ℝ)*R^b⌉₊ L (Real.exp ((m:ℝ)*R^(b+4))) U W ((m:ℝ)*R^(b+6)) r B
    hU hW (by positivity) (Real.exp_pos _).le hm hM hw hd₀ hc hl' hlarge hn hu' hT
    (fun u i => hmode i (flipFrequency s (w u))) hr hB hs haw hd
    (fun i => hl.1 i _ (mul_nonneg (zero_le_one.trans (hh i).1) (zero_le_one.trans (hB i)))
      ((hbound i).trans hUE) (hh i).2.2.2)
    hbound hval (fun u x => (hbudget u x).1) (fun u => hdeg (flipFrequency s (w u)))
    (fun u => hl.2 _ ((modeLinearBudget P₀ e (flipFrequency s (w u)) (fun i => (E i).q i)).trans
      (mul_le_mul_of_nonneg_left hCL (Nat.cast_nonneg m))))
    (fun u x => (hbudget u x).2.1) (fun u x => (hbudget u x).2.2)
  obtain ⟨Q,hq,hden,hall,_,_,_,_,herr⟩ := H
  refine ⟨Q,c*M,familyBits m M,(m:ℝ)*R^(b+6),by positivity,hq,hden,hall,?_,
    family_height_bound hm hR hlog le_rfl,herr⟩
  have hceil : (M:ℝ) ≤ 2*((m:ℝ)*R^(b+2)) := by
    have h₁ : (M:ℝ) < (m:ℝ)*R^(b+2)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [one_le_mul_of_one_le_of_one_le hmp (one_le_pow₀ hR1 (n := b+2))]
  push_cast
  calc
    _ ≤ c * (2 * ((m:ℝ)*R^(b+2))) := by gcongr
    _ = (2*(c:ℝ)) * ((m:ℝ)*R^(b+2)) := by ring
    _ ≤ R * ((m:ℝ)*R^(b+2)) := mul_le_mul_of_nonneg_right hRc (by positivity)
    _ = (m:ℝ)*R^(b+3) := by rw [show b+3=b+2+1 by omega,pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 (by omega)) (by positivity)

#print axioms hpManyDyadicFamily
end Q484.Height


