import Q484.OneEquation.ReceiveLayer
import Q484.QuantFull.ReceiveNodeWindow
import Q484.QuantFull.UniformRowsAt
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.OneEquation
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

open Q484.Signed Q484.Criterion Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Corners Q484.Compression

theorem frequentLayer {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (ker : ∀ z : Fin n → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (Z : E.total.left.Opens) {ρ : Type} [Fintype ρ] (X : ρ → Γ(E.total.left,Z))
    (present : SourcePresentation E Z X)
    (fw : ∀ {r : ℕ} (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb]
      (i : Fin r) (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i)), characterSection84 E emb i q)
    {dim l : ℕ} {T : Type} [Fintype T] [DecidableEq T]
    (bix : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    {base : fieldSource K ⟶ E.total}
    (hx : pointSupport E.total base ∈ Z)
    {k : ℕ} (hk : 2 ≤ k+1)
    {L : Type} [Field L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) (u : T → ℂ)
    (D₁ : let C := receivingRegular E Z X hx
          letI := (sectionConstants C).toAlgebra
          Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
    (P : Fin n → ρ → MvPolynomial ρ K)
    (hp : let C := receivingRegular E Z X hx
          letI := (sectionConstants C).toAlgebra
          ∀ i j, aeval C.coord (P i j) = D₁ i (C.coord j))
    (hD : let C := receivingRegular E Z X hx
          ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
          ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
            sectionValue C.U (D₁ i s) y.toMul.left hy)
    (R₀ : E.points × Additive (T → Kˣ))
    (target : ℝ) (d : ℕ)
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p : ℕ}
    [prime : Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (σ : K →ₐ[ℚ] Cp) (point₀ : Fin n ⊕ T → Cp) (mem : ∀ i, point₀ i ∈ closure (Set.range σ)) :
    let C := receivingRegular E Z X hx
    ∀ (rows : ∀ α : {x : ℝ // 0 ≤ x}, ∃ b : ℕ, ∀ seq aux, PaperScale seq aux →
      ∀ᶠ j in atTop, uniformRowsAt (L := L) E C e exp t bix ιe mark u (fun i => ⇑(D₁ i))
        target k (k+1) d α b (seq j) (aux j))
    (bad : ∀ c w : ℕ, 1 ≤ w → ∀ cost C₂ : ℝ,
      ((towerLargeExponent d w+130:ℕ):ℝ) ≤ cost → 2 ≤ C₂ →
    ∃ m D, PaperScale m D ∧ ∃ accuracy : ℝ, 0 < accuracy ∧
      ∀ K₂ C₀ b₀ cGrid : ℝ, 0 ≤ C₀ → 43 ≤ b₀ →
        b₀+5 ≤ max (10 * ((2*(k+1+65):ℕ):ℝ)) (cost+3) → b₀+2 ≤ cGrid →
      ∃ᶠ r in atTop, ¬ ReceiveLayer (L := L) (p := p) E C e exp t bix ιe mark u D₁ R₀ k d c w
        σ point₀ mem cost target C₂ K₂ C₀ b₀ cGrid accuracy (m r) (D r) ),
    ∀ (c w s : ℕ) (δ : ℝ), 1 ≤ w → ∀ cost C₂ b₀ : ℝ,
    ((towerLargeExponent d w+130:ℕ):ℝ) ≤ cost → 2 ≤ C₂ → 43 ≤ b₀ → b₀+2 ≤ cost →
    let α : {x : ℝ // 0 ≤ x} := ⟨exponent l (k+1), by unfold exponent; positivity⟩
    let z := max (10 * ((2*(k+1+65):ℕ):ℝ)) (cost+3)
    let E₁ := 2*(2*(z+1)+1)
    ∃ m aux, PaperScale m aux ∧ ∃ accuracy : ℝ, 0 < accuracy ∧ ∃ bs br : ℕ,
    ∃ᶠ r in atTop, uniformRowsAt (L := L) E C e exp t bix ιe mark u (fun i => ⇑(D₁ i))
        target k (k+1) d α bs (m r) (aux r) ∧
      receiveRowsAt (L := L) E C e exp t bix ιe (fun i => ⇑(D₁ i)) (k+1) (k+1) d α.val
        (nodeAccuracy E₁ accuracy) (b₀+2) 0 br (m r) (aux r) ∧
      ¬ ReceiveLayer (L := L) (p := p) E C e exp t bix ιe mark u D₁ R₀ k d c w
        σ point₀ mem cost target C₂ (nodeK l c s δ) (nodeC d (k+1) br E₁ accuracy)
        b₀ (b₀+2) accuracy (m r) (aux r) := by
  intro C rows bad c w s δ hw cost C₂ b₀ hcost h₂ hb hu α z E₁
  obtain ⟨m,aux,scale,accuracy,ha,fail⟩ := bad c w hw cost C₂ hcost h₂
  obtain ⟨bs,src⟩ := rows α
  have ht := (nodeParameters l c s d (k+1) 0 E₁ accuracy b₀ cost δ hb hu ha).2.1
  obtain ⟨br,recv⟩ := uniformReceiveRows (L:=L) E e exp hexp onto ker t Z X present fw bix ιe hx hk
    (k+1) d α.property ht (b₀+2) 0 (fun i => ⇑(D₁ i)) hD P hp
  obtain ⟨_,_,hC,_,hbz,_,_,_⟩ := nodeParameters l c s d (k+1) br E₁ accuracy b₀ cost δ hb hu ha
  refine ⟨m,aux,scale,accuracy,ha,bs,br,?_⟩
  have freq := fail (nodeK l c s δ) (nodeC d (k+1) br E₁ accuracy) b₀ (b₀+2) hC hb hbz le_rfl
  exact (freq.and_eventually ((src m aux scale).and (recv m aux scale))).mono
    fun _ h => ⟨h.2.1,h.2.2,h.1⟩
#print axioms frequentLayer
end Q484.OneEquation
