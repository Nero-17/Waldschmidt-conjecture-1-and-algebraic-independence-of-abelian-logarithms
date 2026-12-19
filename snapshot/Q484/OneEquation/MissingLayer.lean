import Q484.OneEquation.PhysicalWitness
import Q484.OneEquation.LayerRows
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


set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
open scoped NumberField
open Q484.Signed IsDedekindDomain
open Matrix
theorem missing_layer
    (R : E.points × Additive (T → Kˣ))
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ex : V →+ fieldRows E.total ℂ) (basis : Module.Basis I ℤ ex.ker) (t : V ≃ₗ[ℂ] (I → ℂ))
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p : ℕ}
    [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    [Algebra K Cp] [IsScalarTower ℚ ℚ_[p] Cp]
    (chart : E.parameters I) (l : E.points →+ (I → Cp)) (hl : E.normalizedLog p chart l)
    (logp : Kˣ →* Multiplicative Cp) (hg : NormalizedLog p (algebraMap K Cp) logp)
    (f : MvPolynomial (I ⊕ T) ℚ)
    (fw : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)
    (small : ∀ i, ‖Sum.elim (l R.1) (fun j => (logp (R.2.toMul j)).toAdd) i‖ ≤ 1)
    (witness : AnalyticWitness (L := L) (p := p) E T I R ex basis t chart l hl logp hg f) :
    ∃ (frame : (I → ℂ) ≃ₗ[ℂ] V) (y : V) (w : T → ℂ),
    (∀ i, frame (Pi.single i 1) = (basis i : V)) ∧
    (∀ z, ex (frame z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) ∧
    complexProductExp (ex.comp frame.toLinearMap.toAddMonoidHom)
      (Sum.elim (frame.symm y) (complexTorusFrame.symm w)) =
      vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorMarked E T R) ∧
    ∀ {d₀ : ℕ} (index : Fin d₀ ≃ Letter (I ⊕ T))
      (K₁ C₁ : ℝ), 0 ≤ C₁ →
      ∀ (u T₁ C₂ : ℝ), 49 ≤ T₁ → 45 ≤ u →
    let ω := (2 : ℂ) * Real.pi * Complex.I
    let expE := ex.comp frame.toLinearMap.toAddMonoidHom
    let u₀ := Sum.elim (frame.symm y) (complexTorusFrame.symm w)
    let v := Sum.elim (t y) w
    let U := ω • period (T := T) (periodMatrix frame t)⁻¹ ω⁻¹
    let σ := IsScalarTower.toAlgHom ℚ K Cp
    let point₀ := Sum.elim (l R.1) (fun i => (logp (R.2.toMul i)).toAdd)
    let mem := mixed_closure_base E chart l hl logp hg R
    let k := Fintype.card (I ⊕ T) * max 2 f.totalDegree - 1
    U *ᵥ v = ω • u₀ ∧ 2 ≤ k+1 ∧
    ∃ m D, PaperScale m D ∧ ∃ accuracy : ℝ, 0 < accuracy ∧
      ∀ K₂ C₀ b₀ cGrid : ℝ, 0 ≤ C₀ → 43 ≤ b₀ →
        b₀+5 ≤ max (10 * ((2*(k+1+65):ℕ):ℝ)) (u+3) → b₀+2 ≤ cGrid →
      ∃ᶠ r in atTop, ¬ LayerRows (L := L) (p := p) E T I expE R u₀ v k index ω U σ point₀ mem
        K₁ C₁ u T₁ C₂ K₂ C₀ b₀ cGrid accuracy (m r) (D r) := by
  obtain ⟨frame,y,w,hframe,ker,marked,all⟩ := physical_witness E T I R ex basis t chart l hl logp hg f witness
  refine ⟨frame,y,w,hframe,ker,marked,?_⟩
  intro d₀ index K₁ C₁ hC₁ u T₁ C₂ hT₁ hu ω expE u₀ v U σ point₀ mem k
  have h := all index K₁ C₁ hC₁ u T₁ C₂ hT₁ hu
  have unit := mixedFrameUnit T frame t
  let d := Fintype.card (Fin (k+1) → Fin d₀)
  let b := 100 * d₀^(k+1) * (k+1)
  refine ⟨h.1,?_,?_⟩
  · have hdim := Fintype.card_pos (α := I ⊕ T)
    have htwo : 2 ≤ Fintype.card (I ⊕ T) * max 2 f.totalDegree :=
      (le_max_left _ _).trans (Nat.le_mul_of_pos_left _ hdim)
    unfold k
    omega
  · have bad := row_obstruction E T I (L := L) (p := p) expE R u₀ v k index b d ω U σ point₀
      mem K₁ C₁ u T₁ C₂ unit.1 unit.2 fw small h.2
    by_contra! good
    refine row_obstruction_false E T I (L := L) (p := p) expE R u₀ v k index ω U σ point₀
      mem K₁ C₁ u T₁ C₂ b d bad ?_
    intro m D scale accuracy hacc
    exact good m D scale accuracy hacc

#print axioms missing_layer
end Q484.OneEquation
