import Q484.QuantFull.ScaledPolyRow
import Q484.QuantFull.PolyArithmetic
import Q484.QuantFull.ReceivePolyAt
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.ChartPhysical Q484.Division Q484.Local
open Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true

open Q484.ReceivingFull Q484.Main Q484.Mixed
open Q484.CompareFull Q484.QuantTheta
open Q484.Tubes Q484.FourierCut
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

open Q484.MovingCompare Q484.Stopping NumberField IsDedekindDomain
open scoped NumberField
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

open Q484.General Q484.Criterion Q484.TraceNext Q484.OnePlaceFull Q484.Upper
set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def receivePolyAlpha {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    {E : VectorExtension A} {n dim l : ℕ} {T ρ : Type} [Fintype T] [DecidableEq T] [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (m aux : ℕ) (α : ℝ) (k d s b₀ : ℕ) [NeZero (m^k)]
    {F : Type} [Field F] [NumberField F] [Algebra K F]
    (label : (Fin n ⊕ T → ZMod (m^k)) →+ vectorPoints E T F) : Prop :=
    let N := m^k
    let R := smoothR m
    let H := (m:ℝ)*R^(d+3)
    let σ := Unit ⊕ (Option (Fin dim) × ρ)
    let scale := precision α m aux
    let J := jetOrder m
    let cut := ⌈42 * scale⌉₊
    let limit := scale*R^(b₀-1)
    let χ := fun u : BoundedFrequency l m => sourceTorusFreq ιe u
    let weights := fun u => gridWeight ιe (χ u)
    ∀ (bits : ℕ) (q : BoundedFrequency l m → MvPolynomial σ F),
      (bits:ℝ) ≤ H →
      (∀ u, ((q u).totalDegree:ℝ) ≤ H) →
      (∀ u (τ : F →+* ℂ), Real.log (1 + ∑ a ∈ (q u).support, ‖τ ((q u).coeff a)‖) ≤ H) →
      (∀ w, (q w).totalDegree ≤ ⌊H⌋₊) →
      jointEnvelope (K := F) (fun z => ∃ w a, (q w).coeff a = z) (2*H) →
      (∀ (τ : F →+* ℂ) w a, ‖τ ((q w).coeff a)‖ ≤ Real.exp (2*H)) →
      (∀ (v : FinitePlace F) w a, v ((q w).coeff a) ≤ (v ((2:F)^bits))⁻¹) →
    let Y := FullGrid (Fin n ⊕ T) N
    let h := mixedDirectionIndex bix ιe
    let P₀ := fun u y (j : Fin l → ℕ) => mixedGridPolynomial bix h C D label y cut (max J (∑ i, j i)) (q (u : BoundedFrequency l m)) j
    let t := fun (u : BoundedFrequency l m) y => torusJet (pureColumnValue bix label y) (pureColumnFreq bix ιe u)
      (fun i => (pureColumnWeight bix ιe u i : F))
    let P := fun u y => Q484.Mixed.jetConvolution (P₀ u y) (fun j => MvPolynomial.C (t u y j))
    let t₀ := ιe.symm (.inl ())
    let W₁ := fun u => markedWeight (Fin n) (χ u) t₀ (fun i => (weights u i : F))
    let Z := fun u (y : Y) j => correctedTorusJet (Fin n) y.1.val N (gridRoot label y) (χ u) t₀ (W₁ u) cut j
    jetRowCosts p place J (fun u y j d => (Q484.Mixed.jetConvolution (P u y) (Z u y) j).coeff d)
      R s limit limit limit

private theorem alphaFiniteFreq (d m : ℕ) : Finite (BoundedFrequency d m) := by
  let f : BoundedFrequency d m → Fin d → Fin (2*m+1) :=
    fun x i => ⟨(x.val i + (m:ℤ)).toNat, by have := x.property i; omega⟩
  apply Finite.of_injective f
  intro x y he
  apply Subtype.ext
  funext i
  have hx := x.property i
  have hy := y.property i
  have he' : (x.val i + (m:ℤ)).toNat = (y.val i + (m:ℤ)).toNat :=
    congrArg Fin.val (congrFun he i)
  omega


theorem alphaPolyArithmetic {seq aux : ℕ → ℕ} (scale : PaperScale seq aux) (α : ℝ) (hα : 0 ≤ α) (k d w s p : ℕ)
    [Fact p.Prime] (δ Hrec : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {n dim l : ℕ} {T ρ : Type} [Fintype T] [DecidableEq T] [Fintype ρ]
    {base : fieldSource K ⟶ E.total}
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (C : RegularChart E.total base ρ) :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (S : Fin n → ρ → MvPolynomial ρ K),
    (∀ a j, aeval C.coord (S a j) = D a (C.coord j)) →
    ∀ b₀ : ℕ, 6*(d+w+50)+131 ≤ b₀ →
    ∀ᶠ j in atTop,
    let m := seq j
    ∀ [NeZero (m^k)] {F : Type} [Field F] [NumberField F] [Algebra K F]
      (label : (Fin n ⊕ T → ZMod (m^k)) →+ vectorPoints E T F)
      (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})],
    ¬ p ∣ m^k → ballThreshold F ≤ (m:ℝ)*(smoothR m)^w →
    ∀ {L₀ : Type} [NontriviallyNormedField L₀] [CompleteSpace L₀] [IsUltrametricDist L₀]
      [CharZero L₀] [Algebra K L₀] {params : E.parameters (Fin n)} {good : chartGood params}
      {ep : (Fin n → L₀) → E.ambientPoints L₀},
    jetControl E params good ep C Hrec δ →
    SectionDirectionsL (E := E) C params good (fun i => D i) →
    ∀ (τ : F →ₐ[K] ℂ) (σ : ↥(primesOverFinset place (𝓞 F)) → F →ₐ[K] L₀),
    (∀ v a, ‖σ v a‖ = ‖algebraMap F (receiveField F p place v) a‖) →
    polyArithmetic C bix p place m s w Hrec label →
    receivePolyAlpha C bix ιe (fun i => D i) p place m (aux j) α k d s b₀ label := by
  let _ := (sectionConstants C).toAlgebra
  intro D S hS b₀ hb₀
  filter_upwards [scaledPolyRow scale d w s p δ Hrec hδ hδ' bix ιe C D S hS,
    scale.precision_square α 0,scale.D_top.eventually (eventually_ge_atTop 1),
    scale.m_top.eventually letterLogSmooth,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (k:ℝ))]
    with j hj hp ha hl hr
  intro m _ F _ _ _ label place _ _ hn hball L₀ _ _ _ _ _ params good ep ctrl hD τ σ hσ hpoly
  obtain ⟨pureLabel,ok,arch,sample,B₀,G₁,H₁,hlb,hs,hcard,hB,hB₀,_,hG₁,hx,hY,hH,hN,hb,hcost,hf,ha',hrec⟩ := hpoly
  unfold receivePolyAlpha
  intro N R H σ₀ prec J cut limit χ weights bits q hbits _ _ hd hc hA hfin
  letI : Finite (BoundedFrequency l m) := alphaFiniteFreq l m
  letI : Fintype (BoundedFrequency l m) := Fintype.ofFinite _
  have hlo : (m:ℝ) ≤ prec := by
    apply le_mul_of_one_le_right (Nat.cast_nonneg m)
    exact Real.one_le_rpow (by exact_mod_cast ha) (mul_nonneg (by norm_num) hα)
  have hhi : prec ≤ (m:ℝ)^2 := by simpa only [Real.rpow_zero,mul_one] using hp
  have hlog : Real.log (N:ℝ) ≤ R^2 := by
    unfold N
    rw [Nat.cast_pow, Real.log_pow,sq]
    exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k)).trans (mul_le_mul_of_nonneg_right hr (smoothR_pos m).le)
  exact hj prec hlo hhi b₀ hb₀ label q pureLabel hlb arch B₀ hB₀ hd hc hx hA hB hY
    place hn hlog hball sample ok hs hcard hf ha' G₁ H₁ hG₁ hH hN hb hcost bits hbits
    ctrl hD τ σ hσ hrec hfin

#print axioms alphaPolyArithmetic
end Q484.QuantTheta

