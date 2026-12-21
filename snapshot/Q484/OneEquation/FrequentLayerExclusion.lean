import Q484.QuantFull.ReceiveLayerOfArithmetic
import Q484.ReceiveOrbit.FrequentLayer
import Q484.ReceiveOrbit.LayerParameters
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
open Q484.AddChange Topology
set_option maxHeartbeats 60000000
set_option maxRecDepth 30000
private theorem receiveFiniteFreq (d m : ℕ) : Finite (BoundedFrequency d m) := by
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

theorem frequent_layer_exclusion {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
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
    {L : Type} [Field L] [CharZero L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) (u : T → ℂ)
    (D₁ : let C := receivingRegular E Z X hx
          letI := (sectionConstants C).toAlgebra
          Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
    (P : Fin n → ρ → MvPolynomial ρ K)
    (hp : let C := receivingRegular E Z X hx
          letI := (sectionConstants C).toAlgebra
          ∀ i j, aeval C.coord (P i j) = D₁ i (C.coord j))
    (harch : let C := receivingRegular E Z X hx
          ∀ y : fieldRows E.total ℂ, ∀ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U,
          ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart C y hy s).germ ()) =
            sectionValue C.U (D₁ i s) y.toMul.left hy)
    (R₀ : E.points × Additive (T → Kˣ))
    (target : ℝ) (d : ℕ)
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p : ℕ}
    [prime : Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    [Algebra K Cp] [IsScalarTower ℚ K Cp]
    [Nonempty (Fin n ⊕ T)]
    (x : Fin n → Cp) (y : T → Cp)
    (mem : ∀ i, Sum.elim x y i ∈ closure (Set.range (IsScalarTower.toAlgHom ℚ K Cp)))
    {ep : (Fin n → Cp) → E.ambientPoints Cp}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {H δ : ℝ} {Cbad : ℕ}
    (hd : 0 < δ) (hd1 : δ ≤ 1) :
    let C := receivingRegular E Z X hx
    let σ := IsScalarTower.toAlgHom ℚ K Cp
    let point₀ := Sum.elim x y
    ∀ (recv : MarkedReceivers (Ω:=L) E p R₀ ep x y good C H δ Cbad mem)
    (hD : SectionDirectionsL (E := E) C params good (fun i => ⇑(D₁ i)))
    (rows : ∀ α : {x : ℝ // 0 ≤ x}, ∃ b : ℕ, ∀ seq aux, PaperScale seq aux →
      ∀ᶠ j in atTop, uniformRowsAt (L := L) E C e exp t bix ιe mark u (fun i => ⇑(D₁ i))
        target k (k+1) d α b (seq j) (aux j))
    (bad : ∀ c w : ℕ, 1 ≤ w → ∀ cost C₂ : ℝ,
      ((towerLargeExponent d w+130:ℕ):ℝ) ≤ cost → 2 ≤ C₂ →
    ∃ m D, PaperScale m D ∧ ∃ accuracy : ℝ, 0 < accuracy ∧
      ∀ K₂ C₀ b₀ cGrid : ℝ, 0 ≤ C₀ → 43 ≤ b₀ →
        b₀+5 ≤ max (10 * ((2*(k+1+65):ℕ):ℝ)) (cost+3) → b₀+2 ≤ cGrid →
      ∃ᶠ r in atTop, ¬ ReceiveLayer (L := L) (p := p) E C e exp t bix ιe mark u D₁ R₀ k d c w
        σ point₀ mem cost target C₂ K₂ C₀ b₀ cGrid accuracy (m r) (D r) ),
    ∀ g c : ℕ,
    let w := layerW d g
    let b₀ := max (6*(d+w+50)+131) (towerLargeExponent d w+131)
    (∀ m aux, PaperScale m aux → ∀ᶠ r in atTop,
      layerArithmetic (L := L) (p := p) E C e exp t bix ιe mark u D₁ R₀ k d c w
        σ point₀ mem c b₀ (m r) (aux r)) → False := by
  intro C σ point₀ recv hD rows bad g c w b₀ ar
  have hw : 1 ≤ w := (layerW_bounds d g).1
  have hb : towerLargeExponent d w + 131 ≤ b₀ := le_max_right _ _
  have hcost : towerLargeExponent d w + 130 ≤ b₀ + 2 := by omega
  have h43 : (43:ℝ) ≤ b₀ := by exact_mod_cast (show 43 ≤ b₀ by omega)
  have hreal : ((towerLargeExponent d w + 130:ℕ):ℝ) ≤ ((b₀+2:ℕ):ℝ) := by exact_mod_cast hcost
  have hu : (b₀:ℝ)+2 ≤ ((b₀+2:ℕ):ℝ) := by simp
  obtain ⟨m,aux,hs,accuracy,hacc,bs,br,fail⟩ :=
    frequentLayer (L := L) (p := p) E e exp hexp onto ker t Z X present fw bix ιe hx hk
      mark u D₁ P hp harch R₀ target d σ point₀ mem rows bad c w c 1 hw (b₀+2 : ℕ) 2 b₀
      hreal le_rfl h43 hu
  have ontoE : Function.Surjective (exp.comp e.toLinearMap.toAddMonoidHom) :=
    onto.comp e.surjective
  have close := receiveLayerOfArithmetic (L := L) (p := p) E C e exp t bix ιe mark u D₁ R₀ k d c w
    x y mem recv hD P hp ontoE ker hk hw hd hd1 c (b₀+2) b₀ target 2 accuracy hcost hb le_rfl hs
  obtain ⟨r,⟨src,nodes,missing⟩,costs,done⟩ :=
    (fail.and_eventually ((ar m aux hs).and close)).exists
  exact missing (done bs br src nodes costs)

#print axioms frequent_layer_exclusion
end Q484.OneEquation
