import Q484.QuantFull.TowerFrequencySize
import Q484.QuantFull.UniformPhysicalCosts
import Q484.QuantFull.ScaledTowerCosts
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
theorem geometricPhysicalCosts {K L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Field L]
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
    (target : ℝ) (k power d : ℕ) (α : {x : ℝ // 0 ≤ x}) (b m aux : ℕ) [Nonempty (Fin n ⊕ T)] [NeZero (m^power)]
    (p : ℕ) [Fact p.Prime] (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (θ C₁ cost C₂ : ℝ) (a₁ c : ℕ) (hα : 2*α.val = (1+θ)*exponent l power)
    (hR : 2^31 ≤ smoothR m) (hx : 0 < Q484.Scales.X m)
    (hc : 2*c ≤ a₁) (hc' : 2*(c:ℝ) ≤ (C₂-1)*smoothR m)
    (hC : towerCutExponent k d b + 41 ≤ C₁)
    (hr : uniformRowsAt (L := L) E C e exp t bix ιe mark u (fun i => ⇑(D₁ i)) target k power d α b m aux)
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
    ∀ (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hl : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
    (ok : Bool × FinitePlace F → FullGrid (Fin n) N → Prop)
    (arch : Bool × InfinitePlace F → FullGrid (Fin n) N → Prop)
    (R₀ : E.points × Additive (T → Kˣ)) (hQ : N • Q = vectorMarked E T R₀)
    (Htor : ℝ)
    (f₀ : FinitePlace F → ℝ) (a₀ : InfinitePlace F → ℝ)
    (hf₀ : ∀ v, 0 ≤ f₀ v) (ha₀ : ∀ v, 0 ≤ a₀ v) (hcost : ∀ v, coefficientCost v f₀ a₀ ≤ Htor)
    (w bz : ℕ) (G recvHeight : ℝ)
    (sample : Finset (FullGrid (Fin n ⊕ T) N)) (hs : sample.Nonempty) (hcard : sample.card = ⌈smoothR m^31⌉₊^2)
    (hpos' : 0 ≤ recvHeight)
    (scale : towerScaleBound ρ dim l bz d w (Fintype.card T) c m G Htor cost)
    (hball : ballThreshold F ≤ (m:ℝ)*(smoothR m)^w)
    (hrx : recvHeight ≤ (m:ℝ)*(smoothR m)^w)
    (ha₀' : ∀ v, a₀ v ≤ (smoothR m)^w),
    let x := (vectorMarked (L := F) E T R₀).2.toMul
    (∀ (v : FinitePlace F) t, v (x t : F) ≤ Real.exp (f₀ v) ∧ v ((x t : F)⁻¹) ≤ Real.exp (f₀ v)) →
    (∀ (v : InfinitePlace F) t, ‖v.embedding (x t : F)‖ ≤ Real.exp (a₀ v) ∧
      ‖v.embedding ((x t : F)⁻¹)‖ ≤ Real.exp (a₀ v)) →
    letI := (sectionConstants C).toAlgebra
    let h := mixedDirectionIndex bix ιe
    ∀ (P : Fin n → ρ → MvPolynomial ρ K),
    (∀ a j, aeval C.coord (P a j) = D₁ a (C.coord j)) →
    let Z := fun a u => MvPolynomial.map (algebraMap K F) (mixedOtherW bix h P a u)
    ∀ (B₀ B G₁ : ℝ) (H₁ : FinitePlace F → ℝ),
    0 ≤ B₀ → B₀ ≤ R^w → B ≤ R^w → 0 ≤ G₁ → G₁ ≤ R^w →
    (∀ t j, (Z t j).totalDegree ≤ bz) →
    jointEnvelope (K := F) (fun z => ∃ t j a, (Z t j).coeff a = z) G →
    (∀ y, jointEnvelope (K := F) (fun z => ∃ i, trueVectorTuple bix C label Q y i = z) B₀) →
    (∀ (φ : F →+* ℂ) t j m, ‖φ ((Z t j).coeff m)‖ ≤ Real.exp G) →
    0 ≤ G → 0 ≤ B →
    (∀ (v : InfinitePlace F) (b : Bool) z, arch (b,v) z →
      rowHeight C (if b then 0 else Q.1) pureLabel z v.embedding ≤ Real.exp B) →
    (∀ v, 0 ≤ H₁ v) → (∀ v : FinitePlace F, (v (N : F))⁻¹ ≤ Real.exp (H₁ v)) →
    (∀ (v : FinitePlace F) (s : Bool) z, ok (s,v) z →
      ∀ (keep : chartKeep C (if s then 0 else Q.1) pureLabel z) j t,
      v (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q.1) pureLabel z j).toMul.left
        (keep j)) ≤ Real.exp (H₁ v)) →
    (∀ s, coefficientCost s H₁ (fun _ => 0) ≤ G₁) →
    let bad := fun v : FinitePlace F => markedBad (T := T) (fun t => ok (t,v))
    let bad' := fun v : InfinitePlace F => markedBad (T := T) (fun t => arch (t,v))
    (∀ v x, (sample.filter fun y => x+y ∈ bad v).card ≤ c) →
    (∀ v x, (sample.filter fun y => x+y ∈ bad' v).card ≤ c) →
    (∀ [Fintype (BoundedFrequency l m)] (bits : ℕ) (poly : BoundedFrequency l m → MvPolynomial σ F),
      (bits:ℝ) ≤ H →
      (∀ w, (poly w).totalDegree ≤ ⌊H⌋₊) →
      jointEnvelope (K := F) (fun z => ∃ w a, (poly w).coeff a = z) (2*H) →
      (∀ (τ : F →+* ℂ) w a, ‖τ ((poly w).coeff a)‖ ≤ Real.exp (2*H)) →
      (∀ (v : FinitePlace F) w a, v ((poly w).coeff a) ≤ (v ((2:F)^bits))⁻¹) →
      let rows := fun freq : BoundedFrequency l m =>
        let b₁ := fun y : FullGrid (Fin n ⊕ T) N => letterCoeff (poly freq) (mixedCoordinates bix (mixedDirectionIndex bix ιe)
          C (fun i => ⇑(D₁ i)) ((y.1.val : F) / N) (fun a => (gridBlock Q label y (a.map bix)).1))
        let extra := fun y => torusJet (pureColumnValue bix label y) (pureColumnFreq bix ιe freq)
          (fun i => (pureColumnWeight bix ιe freq i : F))
        let tor := fun y => torusJet (gridTorus label Q y) (sourceTorusFreq ιe freq)
          (fun i => (gridWeight ιe (sourceTorusFreq ιe freq) i : F))
        fun y => Q484.Mixed.jetConvolution (Q484.Mixed.jetConvolution (b₁ y) (extra y)) (tor y)
      ∀ (w : ↥(receivingPlaces F v₀)) freq i, i ∉ bad w.val → ∀ k, (∑ j, k j) ≤ jetOrder m →
      ‖algebraMap F (receiveField F p v₀ ((receivingIndex F v₀).symm w))
        (rows freq i k)‖ ≤ (2:ℝ)^recvHeight) →
    PhysicalRowCosts (L := K) (K := F) p v₀ power l m ιe θ aux
      ((2:ℝ)^30*((2*l+2:ℕ):ℝ)+2^30*a₁) C₁ cost target C₂ ω (ω • period Ψ ω⁻¹) v
      σ₀ ζ label hinj ho Q hf := by
  intro σ v Ψ M R N F fld nf alg algl st σ₀ hσ₀ im him label hlab Q hinj ho hf hdiv ζ hζ hroot
  letI := vectorAction E T F
  intro H pureLabel hl ok arch R₀ hQ Htor f₀ a₀ hf₀ ha₀ hcost w bz G recvHeight sample hs hcard
    hpos' scale hball hrx ha₀' x hfin harch
  let _ := (sectionConstants C).toAlgebra
  intro h P hp Z B₀ B G₁ H₁ hB₀ hB₀' hB' hG₁₀ hG₁' he hw₁ hx₁ hwA hG hB ha hH hN hb hG₁
  intro bad bad' hbad hbad' hrecv
  refine uniformPhysicalCosts (L := L) E C e exp t bix ιe mark u (fun i => ⇑(D₁ i)) target k power d α b m aux p v₀
    θ C₁ cost C₂ a₁ c hα hR hx hc hc' hC hr σ₀ hσ₀ im him label hlab Q hinj ho hf hdiv ζ hζ hroot ?_
  intro ft bits poly hbits hd hjoint hcplx hfinite rows
  have hrecv' := hrecv bits poly hbits hd hjoint hcplx hfinite
  refine ⟨(m:ℝ)*R^cost, ?_⟩
  refine scaledTowerCosts bix ιe label p v₀ C Q pureLabel hl id poly ok arch R₀ hQ
    (sourceTorusFreq ιe) (fun freq => gridWeight ιe (sourceTorusFreq ιe freq))
    ?_ ?_ f₀ a₀ hf₀ ha₀ hcost c d w bz G cost recvHeight sample hs hcard hpos' scale hball hrx ha₀'
    hfin harch D₁ P hp B₀ B G₁ H₁ hB₀ hB₀' hB' hG₁₀ hG₁' hd he hjoint hw₁ hx₁ hcplx hwA hG hB
    ha hH hN hb hG₁ ?_ ?_ hrecv'
  · exact fun freq => towerFrequencySize ιe freq |>.1
  · exact fun freq => towerFrequencySize ιe freq |>.2
  · intro v z
    refine le_trans (Finset.card_le_card ?_) (hbad v z)
    intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact hy
  · intro v z
    refine le_trans (Finset.card_le_card ?_) (hbad' v z)
    intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact hy

#print axioms geometricPhysicalCosts
end Q484.QuantTheta
