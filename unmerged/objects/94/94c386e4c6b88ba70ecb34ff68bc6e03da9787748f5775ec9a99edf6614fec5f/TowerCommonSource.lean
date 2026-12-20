import Q484.QuantFull.UniformPhysicalCosts
import Q484.QuantFull.EventualTrueRow
import Q484.QuantFull.ReceiveNodeWindow
import Q484.OneEquation.PhysicalSource
import Q484.Mixed.Nonzero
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


open Q484.General Q484.TraceNext Q484.OnePlaceFull Q484.ExtensionsFull Q484.TraceComplex
open Q484.Upper Q484.OneEquation
set_option maxHeartbeats 18000000

theorem towerCommonSource {K L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L]
    [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n dim l : ℕ} {T ρ : Type} [Fintype T] [DecidableEq T] [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) (u : T → ℂ)
    (D₁ : letI := (sectionConstants C).toAlgebra
      Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
    (P : Fin n → ρ → MvPolynomial ρ K)
    (hP : letI := (sectionConstants C).toAlgebra
      ∀ i a, aeval C.coord (P i a) = D₁ i (C.coord a))
    (R₀ : E.points × Additive (T → Kˣ))
    (k d ef w c : ℕ) (hw : 1 ≤ w) [Nonempty (Fin n ⊕ T)]
    (θ target C₂ : ℝ) (hθ : 0 < θ) (h₂ : 2 ≤ C₂)
    {seq aux : ℕ → ℕ} (hs : PaperScale seq aux) :
    let α : {x : ℝ // 0 ≤ x} := ⟨(1+θ)*exponent l k/2, by unfold exponent; positivity⟩
    ∀ᶠ j in atTop,
    let m := seq j
    ∀ [NeZero (m^k)] (b : ℕ) (C₀ cost : ℝ),
    towerCutExponent k d b + 41 ≤ C₀ →
    ((towerLargeExponent d w + 130:ℕ):ℝ) ≤ cost - 1 →
    uniformRowsAt (L := L) E C e exp t bix ιe mark u (fun i => D₁ i) target k k d α b m (aux j) →
    ∀ (p : ℕ) [Fact p.Prime] (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})],
    let v := Sum.elim (t mark) u
    let Ψ := LinearMap.toMatrix' (e.trans t).symm.toLinearMap
    let U := ω • period (T := T) Ψ ω⁻¹
    let N := m^k
    ∀ {F : Type}
      [Field F] [NumberField F] [Algebra K F] [IsScalarTower ℚ K F] [Algebra F L] [IsScalarTower K F L]
      (σ₀ : F →ₐ[ℚ] ℂ) (hσ₀ : ∀ x, σ₀ x = algebraMap L ℂ (algebraMap F L x))
      (im : F) (him : σ₀ im = Complex.I)
      (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
      (hlab : ∀ a, vectorEmbedding E T (towerPoints K L ℂ E.total)
        (algebraMap L ℂ) (vectorTower E T F L (label a)) =
        periodValue (complexProductExp (exp.comp e.toLinearMap.toAddMonoidHom)) N a)
      (Q : vectorPoints E T F)
      (hinj : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ a, label a = y)
      (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q)
      (hdiv : vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
        (vectorTower E T F L Q) = complexProductExp (exp.comp e.toLinearMap.toAddMonoidHom)
          ((N : ℂ)⁻¹ • Sum.elim (e.symm mark) (complexTorusFrame.symm u)))
      (ζ : F) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ^N = 1),
    letI := vectorAction E T F
    ∀ (g : (F ≃ₐ[K] F) → (Matrix (Fin l) (Fin l) (ZMod N))ˣ),
    (∀ gal₀, g gal₀ = reindexUnit ιe (globalLetter label hinj ho Q hf gal₀)) →
    N • Q = vectorMarked E T R₀ →
    (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^ef →
    towerArithmetic C bix ιe (fun i => D₁ i) p v₀ m d c w label Q →
    complexBallApproximation F →
    CommonSource (k:=k) (d:=l) (m:=m) (F:=F) K θ (aux j) (nodeK l c c 1) C₀
      (cost-1) target C₂ g ((periodDiagonal ω U * jetMatrix v).submatrix ιe ιe)ᵀ := by
  intro α
  have ht := smooth_top.comp hs.m_top
  filter_upwards [eventualTrueRow E C bix ιe D₁ P hP R₀ d ef w c hw hs,
    ht.eventually (eventually_ge_atTop (2^31)),ht.eventually (eventually_ge_atTop (2*(c:ℝ))),
    hs.m_top.eventually (eventually_gt_atTop 1)] with j tru hr hc hm
  intro m _ b C₀ cost hC hcost rows p _ v₀ _ _ v Ψ U N F _ _ _ _ _ _ σ₀ hσ₀ im him
  intro label hlab Q hinj ho hf hdiv ζ hζ hroot
  letI := vectorAction E T F
  intro g hg hQ hdis tower fw
  have hω : ω ≠ 0 := complexTorusPeriod_ne
  have hU : U.det ≠ 0 := by
    apply isUnit_iff_ne_zero.mp
    apply mixed_det_unit (T := T) hω (LinearMap.toMatrix' (e.trans t).toLinearMap) Ψ
    unfold Ψ
    rw [← LinearMap.toMatrix'_comp]
    have hid : (e.trans t).symm.toLinearMap.comp (e.trans t).toLinearMap = LinearMap.id := by
      ext x i
      exact congrFun ((e.trans t).symm_apply_apply x) i
    first | rw [hid, LinearMap.toMatrix'_id] | skip
    all_goals
      have hid' : (e.trans t).toLinearMap.comp (e.trans t).symm.toLinearMap = LinearMap.id := by
        ext x i
        exact congrFun ((e.trans t).apply_symm_apply x) i
      rw [hid', LinearMap.toMatrix'_id]
  have hx : 0 < X m := Real.logb_pos (by norm_num) (by exact_mod_cast hm)
  have hR : 1 ≤ smoothR m := le_trans (by norm_num : (1:ℝ) ≤ 2^31) hr
  have hcost' : 2*(c:ℝ) ≤ (C₂-1)*smoothR m :=
    le_trans hc (le_mul_of_one_le_left (smoothR_pos _).le (by linarith only [h₂]))
  have hnode : 2*c ≤ nodeRank c c 1 := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) c]) (nodeRankBounds l c c (le_refl 1)).2
  refine physicalSource k l m ιe θ (aux j) (nodeK l c c 1) C₀ (cost-1) target C₂
    ω U v g σ₀ ζ label hinj ho Q hf hg hω hU ?_
  refine physicalSourceOfCosts p v₀ k l m ιe θ (aux j) (nodeK l c c 1) C₀ (cost-1) target C₂
    ω U v σ₀ ζ label hinj ho Q hf fw ?_
  refine uniformPhysicalCosts E C e exp t bix ιe mark u (fun i => D₁ i) target k k d α b m
    (aux j) p v₀ θ C₀ (cost-1) C₂ (nodeRank c c 1) c (by change 2*((1+θ)*exponent l k/2) = _; ring)
    hr hx hnode hcost' hC rows σ₀ hσ₀ im him label hlab Q hinj ho hf hdiv ζ hζ hroot ?_
  intro ft bits poly hbits hd hjoint harch hfin
  have ht₁ := tru p v₀ k (towerLargeExponent d w+130) (towerLargeExponent d w+131) le_rfl le_rfl
    label Q hQ hdis tower bits poly hbits hd hjoint harch hfin
  have hle : (m:ℝ)*smoothR m^(towerLargeExponent d w+130) ≤ (m:ℝ)*smoothR m^(cost-1) := by
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hcost) (Nat.cast_nonneg _)
  exact ⟨_,ht₁.mono (mul_le_mul_of_nonneg_right hle (Real.log_nonneg (by norm_num))) le_rfl hle⟩

#print axioms towerCommonSource
end Q484.QuantTheta
