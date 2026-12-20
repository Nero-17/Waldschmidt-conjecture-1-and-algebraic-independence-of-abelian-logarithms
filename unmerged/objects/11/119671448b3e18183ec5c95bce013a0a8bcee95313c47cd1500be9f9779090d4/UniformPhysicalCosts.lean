import Q484.OneEquation.PhysicalRowCosts
import Q484.QuantFull.TowerDeleted
import Q484.QuantFull.DyadicTowerHeight
import Q484.QuantFull.UniformRowsAt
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

private theorem towerFiniteFreq (d m : ℕ) : Finite (BoundedFrequency d m) := by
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

theorem uniformPhysicalCosts {K L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L]
    [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n dim l : ℕ} {T ρ : Type} [Fintype T] [DecidableEq T] [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) (u : T → ℂ)
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U))
    (target : ℝ) (k power d : ℕ) (α : {x : ℝ // 0 ≤ x}) (b m aux : ℕ) [Nonempty (Fin n ⊕ T)] [NeZero (m^power)]
    (p : ℕ) [Fact p.Prime] (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (θ C₁ cost C₂ : ℝ) (a₁ c : ℕ) (hα : 2*α.val = (1+θ)*exponent l power)
    (hR : 2^31 ≤ smoothR m) (hx : 0 < Q484.Scales.X m)
    (hc : 2*c ≤ a₁) (hc' : 2*(c:ℝ) ≤ (C₂-1)*smoothR m)
    (hC : towerCutExponent k d b + 41 ≤ C₁)
    (hr : uniformRowsAt (L := L) E C e exp t bix ιe mark u D target k power d α b m aux)
    :
    let σ := Unit ⊕ (Option (Fin dim) × ρ)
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
    let H := (m:ℝ)*R^(d+3)
    (∀ [Fintype (BoundedFrequency l m)] (bits : ℕ) (poly : BoundedFrequency l m → MvPolynomial σ F),
      (bits:ℝ) ≤ H →
      (∀ w, (poly w).totalDegree ≤ ⌊H⌋₊) →
      jointEnvelope (K := F) (fun z => ∃ w a, (poly w).coeff a = z) (2*H) →
      (∀ (τ : F →+* ℂ) w a, ‖τ ((poly w).coeff a)‖ ≤ Real.exp (2*H)) →
      (∀ (v : FinitePlace F) w a, v ((poly w).coeff a) ≤ (v ((2:F)^bits))⁻¹) →
      let rows := fun freq : BoundedFrequency l m =>
        let b₁ := fun y : FullGrid (Fin n ⊕ T) N => letterCoeff (poly freq) (mixedCoordinates bix (mixedDirectionIndex bix ιe)
          C D ((y.1.val : F) / N) (fun a => (gridBlock Q label y (a.map bix)).1))
        let extra := fun y => torusJet (pureColumnValue bix label y) (pureColumnFreq bix ιe freq)
          (fun i => (pureColumnWeight bix ιe freq i : F))
        let tor := fun y => torusJet (gridTorus label Q y) (sourceTorusFreq ιe freq)
          (fun i => (gridWeight ιe (sourceTorusFreq ιe freq) i : F))
        fun y => Q484.Mixed.jetConvolution (Q484.Mixed.jetConvolution (b₁ y) (extra y)) (tor y)
      ∃ recv : ℝ, jetRowCosts p v₀ (jetOrder m) (fun w y j (_ : Unit) => rows w y j)
        R c ((m:ℝ)*R^cost*Real.log 2) recv ((m:ℝ)*R^cost)) →
    PhysicalRowCosts (L := K) (K := F) p v₀ power l m ιe θ aux
      ((2:ℝ)^30*((2*l+2:ℕ):ℝ)+2^30*a₁) C₁ cost target C₂ ω (ω • period Ψ ω⁻¹) v
      σ₀ ζ label hinj ho Q hf := by
  intro σ v Ψ M R N F fld nf alg algl st σ₀ hσ₀ im him label hlab Q hinj ho hf hdiv ζ hζ hroot
  letI := vectorAction E T F
  intro H costs
  obtain ⟨hr₁,hl,hfloor,hn,hlm,side,hnz,rest⟩ := hr
  obtain ⟨bits,bad,hbits,hbad,prop⟩ := rest
  obtain ⟨_,poly,hpoly⟩ := prop σ₀ hσ₀ im him label hlab Q hinj ho hf hdiv
  obtain ⟨hd,hjoint,harch,hfin⟩ := dyadicTowerHeight poly bits im (dyadicTowerI σ₀ him) hbits
    (fun u => (hpoly u).1) (fun u => (hpoly u).2.1) (fun u => (hpoly u).2.2.1)
  unfold PhysicalRowCosts
  intro N' β R' J₀
  letI : Finite (BoundedFrequency l m) := towerFiniteFreq l m
  letI : Fintype (BoundedFrequency l m) := Fintype.ofFinite _
  letI : Nonempty β := Fin.pos_iff_nonempty.mp (Nat.ceil_pos.mpr (pow_pos hx 3))
  intro goal run
  obtain ⟨recv,hcost⟩ := costs bits poly hbits hd hjoint harch hfin
  have hscale : precision α.val m aux = (m:ℝ)*(aux:ℝ)^((1+θ)*exponent l power) := by
    unfold precision
    rw [hα]
  have hs := side C₁ hC
  let ℓ := ⌈precision α.val m aux * R ^ towerCutExponent k d b⌉₊
  refine run hζ hroot _ c 1 recv (fun _ => bad) _ (towerDeleted hR (JetIndex l J₀) bad hbad)
    hc' (fun _ => le_rfl) ?_ hcost ℓ (2*l+2) a₁ hl hr₁ hn hc rfl ?_ hlm le_rfl ?_
  · exact fun w => (hpoly w).2.2.2.1
  · rw [← hscale]
    exact hs
  · intro g _ w
    rw [← hscale]
    exact (hpoly w).2.2.2.2 C₁ hC g

#print axioms uniformPhysicalCosts
end Q484.QuantTheta
