import Q484.OneEquation.RowObstruction
import Q484.Scales.UniformTower
namespace Q484.OneEquation
open Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

open Q484.CompareFull Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Smooth Q484.Corners Q484.Compression
open Q484.Mixed Q484.Division Q484.Geometry NumberField
open scoped CategoryTheory.MonObj
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} (E : VectorExtension A) (T I : Type)
  [Fintype T] [Fintype I] [Nonempty (I ⊕ T)] [DecidableEq I] [DecidableEq T]
  [CharZero L] [IsAlgClosed L] [AlgebraicGeometry.IsIntegral A.variety.left]
  [NumberField K] [IsGalois K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]


set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
open scoped NumberField
open Q484.Signed IsDedekindDomain
open Matrix
open Q484.QuantTheta
def LayerRows (expE : (I → ℂ) →+ fieldRows E.total ℂ)
    (R : E.points × Additive (T → Kˣ)) (u₀ v : I ⊕ T → ℂ)
    (k : ℕ) {d₀ : ℕ} (index : Fin d₀ ≃ Letter (I ⊕ T))
    (ω : ℂ) (U : Matrix (I ⊕ T) (I ⊕ T) ℂ)
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p : ℕ}
    [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (σ : K →ₐ[ℚ] Cp) (point₀ : I ⊕ T → Cp) (mem : ∀ i, point₀ i ∈ closure (Set.range σ))
    (K₁ C₁ u T₁ C₂ : ℝ)
    (K₂ C₀ b₀ cGrid accuracy : ℝ) (m D : ℕ) : Prop :=
    let v₀ := markedPlace σ.toRingHom
    ∀ [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})],
    let z := max (10 * ((2*(k+1+65):ℕ):ℝ)) (u+3)
    let E₁ := 2*(2*(z+1)+1)
    let τ := groundMap p σ
    let Γ := fun i => (⟨point₀ i,mem i⟩ : cmBaseClosure p σ)
    let N := m^(k+1)
    let ef := (k+1)*(Fintype.card I ^ 2 + Fintype.card I + 1 + Fintype.card T + 1)+1
    ∀ [NeZero N], ¬ p ∣ N →
    ∀ (F : IntermediateField K L) [NumberField F] [FiniteDimensional K F] [Normal K F]
      (Q : vectorPoints E T F),
    N • Q = vectorMarked E T R →
    vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
      (vectorTower E T F L Q) = complexProductExp expE ((N : ℂ)⁻¹ • u₀) →
    letI := vectorAction E T F
    ∀ (label : (I ⊕ T → ZMod N) →+ vectorPoints E T F),
      (∀ w, vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
        (vectorTower E T F L (label w)) = periodValue (complexProductExp expE) N w) →
    ∀ (hi : Function.Injective label)
      (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
      (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q)
      (ρ : ∀ v, ↥(cmBaseClosure p σ) →+* receiveField F p v₀ v),
      (∀ v, Isometry (ρ v)) → (∀ v a, ρ v (τ a) =
        algebraMap F (receiveField F p v₀ v) (algebraMap K F a)) →
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^ef →
    ∀ (σ₀ : F →ₐ[ℚ] ℂ), (∀ x : F, σ₀ x = algebraMap L ℂ (x : L)) →
    ∀ im : F, σ₀ im = Complex.I → ∀ ζ : F, σ₀ ζ = ZMod.stdAddChar (1 : ZMod N) →
      ζ ^ N = 1 →
      PhysicalRowCosts (L := K) (K := F) p v₀ (k+1) d₀ m index 1
          (D:ℝ) K₁ C₁ u T₁ C₂ ω U v σ₀ ζ label hi ho Q hf ∧
        QualitativeRows K m D (k+1) d₀ p index E₁ K₂ C₀ accuracy
          b₀ cGrid u T₁ C₂ F v₀ (fun w l => ρ w (Γ l)) ω U v σ₀

theorem row_obstruction_false (expE : (I → ℂ) →+ fieldRows E.total ℂ)
    (R : E.points × Additive (T → Kˣ)) (u₀ v : I ⊕ T → ℂ)
    (k : ℕ) {d₀ : ℕ} (index : Fin d₀ ≃ Letter (I ⊕ T))
    (ω : ℂ) (U : Matrix (I ⊕ T) (I ⊕ T) ℂ)
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p : ℕ}
    [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (σ : K →ₐ[ℚ] Cp) (point₀ : I ⊕ T → Cp) (mem : ∀ i, point₀ i ∈ closure (Set.range σ))
    (K₁ C₁ u T₁ C₂ : ℝ) (b d : ℕ)
    (tower : RowObstruction (L := L) (p := p) E T I expE R u₀ v k index b d ω U σ point₀ mem
      K₁ C₁ u T₁ C₂)
    (good : ∀ m D, PaperScale m D → ∀ accuracy : ℝ, 0 < accuracy →
      ∃ K₂ C₀ b₀ cGrid : ℝ, 0 ≤ C₀ ∧ 43 ≤ b₀ ∧
        b₀+5 ≤ max (10 * ((2*(k+1+65):ℕ):ℝ)) (u+3) ∧ b₀+2 ≤ cGrid ∧
      ∀ᶠ r in atTop, LayerRows (L := L) (p := p) E T I expE R u₀ v k index ω U σ point₀ mem
        K₁ C₁ u T₁ C₂ K₂ C₀ b₀ cGrid accuracy (m r) (D r)) : False := by
  unfold RowObstruction at tower
  let v₀ := markedPlace σ.toRingHom
  obtain ⟨hm,hover,data⟩ := tower
  obtain ⟨j,q,hj,hD,sel,scale,small,rest⟩ := data
  let m := fun r => sampledIndex (Q484.General.stageSystem (fun x => ∏ i, (periodVector ω U v ∘ index) (x i))
        (symmetryForms (Fin d₀) (k+1)) d (level b d) (cutoff b) r (j r)) (primeWindowSet (window b r (j r))) (q r)
  let N := fun r => (m r)^(k+1)
  obtain ⟨F,nf,fin,hn,Q,g,i,hi,accuracy,hacc,fail⟩ := rest
  letI : ∀ r, NumberField (F r) := nf
  letI : ∀ r, FiniteDimensional K (F r) := fin
  obtain ⟨K₂,C₀,b₀,cGrid,hC₀,hb₀,hbz,hbc,ok⟩ := good _ _ scale accuracy hacc
  obtain ⟨r,⟨hp',nz,hQ,hdiv,more⟩,row⟩ :=
    ((fail K₂ C₀ hC₀ b₀ cGrid hb₀ hbz hbc).and_eventually ok).exists
  letI : NeZero (N r) := nz
  letI : Normal K (F r) := hn r
  letI := vectorAction E T (F r)
  obtain ⟨label,hlab,hinj,honto,hfixed,hg,ρ,isom,hρ,bound,σ₀,hσ₀,hI,ζ,hζ,hroot,test⟩ := more
  exact test (row hp' (F r) (Q r) hQ hdiv label hlab hinj honto hfixed ρ isom hρ bound
    σ₀ hσ₀ (algebraMap K (F r) i) hI ζ hζ hroot)

#print axioms row_obstruction_false
end Q484.OneEquation
