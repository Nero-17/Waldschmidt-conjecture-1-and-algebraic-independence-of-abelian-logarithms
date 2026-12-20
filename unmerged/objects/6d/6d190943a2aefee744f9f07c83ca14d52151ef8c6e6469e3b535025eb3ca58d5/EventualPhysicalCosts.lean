import Q484.QuantFull.GeometricPhysicalCosts
import Q484.QuantFull.TowerArithmetic
import Q484.QuantFull.EventualTowerScaleBound
import Q484.QuantFull.FixedTowerZ
import Q484.ChartPhysical.MarkedTorusCosts
import Q484.OneEquation.LayerBall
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

open Q484.General
open scoped Fin.CommRing
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 20000000
theorem eventualPhysicalCosts {K L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L]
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
    (hp : letI := (sectionConstants C).toAlgebra
      ∀ i a, aeval C.coord (P i a) = D₁ i (C.coord a))
    (R₀ : E.points × Additive (T → Kˣ))
    (target : ℝ) (k power d : ℕ) (α : {x : ℝ // 0 ≤ x}) (b ef w c : ℕ) [Nonempty (Fin n ⊕ T)]
    (hw : 1 ≤ w) {seq aux : ℕ → ℕ} (hs : PaperScale seq aux)
    (hr : ∀ᶠ j in atTop, uniformRowsAt (L := L) E C e exp t bix ιe mark u (fun i => ⇑(D₁ i))
      target k power d α b (seq j) (aux j)) :
    ∀ᶠ j in atTop, let m := seq j
    ∀ [NeZero (m^power)]
    (p : ℕ) [Fact p.Prime] (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (θ C₁ cost C₂ : ℝ) (a₁ : ℕ) (hα : 2*α.val = (1+θ)*exponent l power)
    (hc : 2*c ≤ a₁) (hC₂ : 2 ≤ C₂) (hC : towerCutExponent k d b + 41 ≤ C₁)
    (hcost : ((towerLargeExponent d w+130:ℕ):ℝ) ≤ cost),
    let v := Sum.elim (t mark) u
    let Ψ := LinearMap.toMatrix' (e.trans t).symm.toLinearMap
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix v).submatrix ιe ιe)ᵀ
    let R := smoothR m
    let N := m ^ power
    ∀ {F : Type}
      [Field F] [NumberField F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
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
    N • Q = vectorMarked E T R₀ →
    (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^ef →
    towerArithmetic C bix ιe (fun i => ⇑(D₁ i)) p v₀ m d c w label Q →
    PhysicalRowCosts (L := K) (K := F) p v₀ power l m ιe θ (aux j)
      ((2:ℝ)^30*((2*l+2:ℕ):ℝ)+2^30*a₁) C₁ cost target C₂ ω (ω • period Ψ ω⁻¹) v
      σ₀ ζ label hinj ho Q hf := by
  let h := mixedDirectionIndex bix ιe
  obtain ⟨bz,G,hG,hz⟩ := fixedTowerZ (mixedOtherW bix h P)
  obtain ⟨Htor,hHtor,hmarked⟩ := markedTorusCosts (E := E) R₀
  have ht := smooth_top.comp hs.m_top
  filter_upwards [hr,eventualTowerScaleBound hs ρ T dim l bz d w c hG hHtor, layerBallCost hs ef,
    ht.eventually (eventually_ge_atTop (2^31)), ht.eventually (eventually_ge_atTop (2*c:ℝ)),
    ht.eventually (eventually_ge_atTop Htor), hs.m_top.eventually (eventually_ge_atTop 2)]
    with j hj scale ball hR hcR htor hm
  intro m nz p hp₀ v₀ hm₀ hv θ C₁ cost C₂ a₁ hα hc hC₂ hC hcost v Ψ N F fld nf alg algl st
    σ₀ hσ₀ im him label hlab Q hinj ho hf hdiv ζ hζ hroot
  let R := smoothR m
  letI := vectorAction E T F
  intro hQ hdis data
  obtain ⟨pureLabel,ok,arch,recvHeight,sample,B₀,B,G₁,H₁,hl,hs₀,hcard,hpos',hrx,hB₀,hB₀',hB',
    hG₁₀,hG₁',hx₁,hB,ha,hH,hN,hb,hG₁,hbad,hbad',hrecv⟩ := data
  obtain ⟨f₀,a₀,hf₀,ha₀,hfee,hmax,hfin,harch⟩ := hmarked F
  obtain ⟨he,hw₁,hwA⟩ := hz F
  have hball := ball F hdis w (Nat.cast_nonneg _)
  rw [Real.rpow_natCast] at hball
  have hx : 0 < Q484.Scales.X m := Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < m from hm))
  have hr₁ : 1 ≤ R := le_trans (by norm_num) (show 2^31 ≤ R from hR)
  have hc' : 2*(c:ℝ) ≤ (C₂-1)*R := le_trans hcR (le_mul_of_one_le_left
    (zero_le_one.trans hr₁) (by linarith))
  have ha₀' : ∀ v, a₀ v ≤ R^w := fun v =>
    (hmax v).trans (le_trans htor (le_self_pow₀ hr₁ (Nat.ne_of_gt hw)))
  exact geometricPhysicalCosts (L := L) E C e exp t bix ιe mark u D₁ target k power d α b m
    (aux j) p v₀ θ C₁ cost C₂ a₁ c hα hR hx hc hc' hC hj σ₀ hσ₀ im him label hlab Q hinj ho hf
    hdiv ζ hζ hroot pureLabel hl ok arch R₀ hQ Htor f₀ a₀ hf₀ ha₀ hfee w bz G recvHeight sample
    hs₀ hcard hpos' (scale cost hcost) hball hrx ha₀' hfin harch P hp B₀ B G₁ H₁ hB₀ hB₀' hB'
    hG₁₀ hG₁' he hw₁ hx₁ hwA hG hB ha hH hN hb hG₁ hbad hbad' hrecv

#print axioms eventualPhysicalCosts
end Q484.QuantTheta
