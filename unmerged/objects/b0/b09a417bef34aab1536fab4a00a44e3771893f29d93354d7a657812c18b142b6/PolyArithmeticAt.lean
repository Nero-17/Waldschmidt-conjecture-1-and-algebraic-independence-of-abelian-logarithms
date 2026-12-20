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

private theorem polyFiniteFreq (d m : ℕ) : Finite (BoundedFrequency d m) := by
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


theorem polyArithmeticAt {seq aux : ℕ → ℕ} (scale : PaperScale seq aux) (k d w s p : ℕ)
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
    ∀ [NeZero (m^(k+1))] {F : Type} [Field F] [NumberField F] [Algebra K F]
      (label : (Fin n ⊕ T → ZMod (m^(k+1))) →+ vectorPoints E T F)
      (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})],
    ¬ p ∣ m^(k+1) → ballThreshold F ≤ (m:ℝ)*(smoothR m)^w →
    ∀ {L₀ : Type} [NontriviallyNormedField L₀] [CompleteSpace L₀] [IsUltrametricDist L₀]
      [CharZero L₀] [Algebra K L₀] {params : E.parameters (Fin n)} {good : chartGood params}
      {ep : (Fin n → L₀) → E.ambientPoints L₀},
    jetControl E params good ep C Hrec δ →
    SectionDirectionsL (E := E) C params good (fun i => D i) →
    ∀ (τ : F →ₐ[K] ℂ) (σ : ↥(primesOverFinset place (𝓞 F)) → F →ₐ[K] L₀),
    (∀ v a, ‖σ v a‖ = ‖algebraMap F (receiveField F p place v) a‖) →
    polyArithmetic C bix p place m s w Hrec label →
    receivePolyAt C bix ιe (fun i => D i) p place m (aux j) k d s b₀ label := by
  let _ := (sectionConstants C).toAlgebra
  intro D S hS b₀ hb₀
  filter_upwards [scaledPolyRow scale d w s p δ Hrec hδ hδ' bix ιe C D S hS,
    scale.precision_square (exponent l (k+1)) 0,scale.D_top.eventually (eventually_ge_atTop 1),
    scale.m_top.eventually letterLogSmooth,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop ((k+1:ℕ):ℝ))]
    with j hj hp ha hl hr
  intro m _ F _ _ _ label place _ _ hn hball L₀ _ _ _ _ _ params good ep ctrl hD τ σ hσ hpoly
  obtain ⟨pureLabel,ok,arch,sample,B₀,G₁,H₁,hlb,hs,hcard,hB,hB₀,_,hG₁,hx,hY,hH,hN,hb,hcost,hf,ha',hrec⟩ := hpoly
  unfold receivePolyAt
  intro N R H σ₀ prec J cut limit χ weights bits q hbits _ _ hd hc hA hfin
  letI : Finite (BoundedFrequency l m) := polyFiniteFreq l m
  letI : Fintype (BoundedFrequency l m) := Fintype.ofFinite _
  have hlo : (m:ℝ) ≤ prec := by
    apply le_mul_of_one_le_right (Nat.cast_nonneg m)
    exact Real.one_le_rpow (by exact_mod_cast ha) (by unfold exponent; positivity)
  have hhi : prec ≤ (m:ℝ)^2 := by simpa only [Real.rpow_zero,mul_one] using hp
  have hlog : Real.log (N:ℝ) ≤ R^2 := by
    unfold N
    rw [Nat.cast_pow, Real.log_pow,sq]
    exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (k+1))).trans (mul_le_mul_of_nonneg_right hr (smoothR_pos m).le)
  exact hj prec hlo hhi b₀ hb₀ label q pureLabel hlb arch B₀ hB₀ hd hc hx hA hB hY
    place hn hlog hball sample ok hs hcard hf ha' G₁ H₁ hG₁ hH hN hb hcost bits hbits
    ctrl hD τ σ hσ hrec hfin

#print axioms polyArithmeticAt
end Q484.QuantTheta
