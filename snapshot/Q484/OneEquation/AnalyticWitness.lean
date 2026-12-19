import Q484.OneEquation.AnalyticJetTower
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
def AnalyticWitness
    (R : E.points × Additive (T → Kˣ))
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ex : V →+ fieldRows E.total ℂ) (basis : Module.Basis I ℤ ex.ker) (t : V ≃ₗ[ℂ] (I → ℂ))
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p : ℕ}
    [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    [Algebra K Cp] [IsScalarTower ℚ ℚ_[p] Cp]
    (chart : E.parameters I) (l : E.points →+ (I → Cp)) (hl : E.normalizedLog p chart l)
    (logp : Kˣ →* Multiplicative Cp) (hg : NormalizedLog p (algebraMap K Cp) logp)
    (f : MvPolynomial (I ⊕ T) ℚ) : Prop :=
    ∃ (frame : (I → ℂ) ≃ₗ[ℂ] V) (y : V) (w : T → ℂ),
    (∀ i, frame (Pi.single i 1) = (basis i : V)) ∧
    (∀ z, ex (frame z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) ∧
    complexProductExp (ex.comp frame.toLinearMap.toAddMonoidHom)
      (Sum.elim (frame.symm y) (complexTorusFrame.symm w)) =
      vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorMarked E T R) ∧
    ∀ {d₀ : ℕ} (index : Fin d₀ ≃ Letter (I ⊕ T))
      (power : ℕ) (K₁ C₁ : ℝ), 0 ≤ C₁ →
      ∀ (u T₁ A₁ C₂ : ℝ), 49 ≤ T₁ → 45 ≤ u → ∀ den₀ : ℕ, 0 < den₀ →
    let ω := (2 : ℂ) * Real.pi * Complex.I
    let expE := ex.comp frame.toLinearMap.toAddMonoidHom
    let u₀ := Sum.elim (frame.symm y) (complexTorusFrame.symm w)
    let v := Sum.elim (t y) w
    let U := ω • period (T := T) (periodMatrix frame t)⁻¹ ω⁻¹
    let σ := IsScalarTower.toAlgHom ℚ K Cp
    let point₀ := Sum.elim (l R.1) (fun i => (logp (R.2.toMul i)).toAdd)
    let mem := mixed_closure_base E chart l hl logp hg R
    let k := Fintype.card (I ⊕ T) * max 2 f.totalDegree - 1
    let d := Fintype.card (Fin (k+1) → Fin d₀)
    let b := 100 * d₀^(k+1) * (k+1)
    U *ᵥ v = ω • u₀ ∧
    AnalyticJetTower (L := L) (p := p) E T I expE R u₀ v k index b d ω U σ point₀ mem
      power K₁ C₁ u T₁ A₁ C₂ den₀

theorem analytic_witness (refs : MixedArithmeticReferences) (cd : productKummerLower)
    [IsAlgClosure K L]
    (R : E.points × Additive (T → Kˣ))
    (dense : DenseRange (fun n : ℤ => pointSupport A.variety
      (n • E.project (fieldSource K) R.1).toMul))
    (tors powers : Subgroup Kˣ) (a b₁ : T → Kˣ) (hb : ∀ i, b₁ i ∈ powers)
    (hind : ∀ m : T → ℤ, (∏ i, a i ^ m i) ∈ tors ⊔ powers → m = 0)
    (k₀ : ℕ) (hk₀ : 0 < k₀) (units : R.2.toMul = fun i => (a i / b₁ i) ^ k₀)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ex : V →+ fieldRows E.total ℂ) (onto : Function.Surjective ex)
    (basis : Module.Basis I ℤ ex.ker) (t : V ≃ₗ[ℂ] (I → ℂ))
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p : ℕ}
    [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    [Algebra K Cp] [IsScalarTower ℚ ℚ_[p] Cp]
    (chart : E.parameters I) (l : E.points →+ (I → Cp)) (hl : E.normalizedLog p chart l)
    (logp : Kˣ →* Multiplicative Cp) (hg : NormalizedLog p (algebraMap K Cp) logp)
    (f : MvPolynomial (I ⊕ T) ℚ) (hf : f ≠ 0)
    (zero : aeval (Sum.elim (l R.1) (fun i => (logp (R.2.toMul i)).toAdd)) f = 0)
    (imag : K) (himag : imag^2 = -1)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (cut : ArithmeticCut (L := L) E T I R ex basis t f p
      (aeval (Sum.elim (l R.1) (fun i => (logp (R.2.toMul i)).toAdd)) f)) :
    AnalyticWitness (L := L) (p := p) E T I R ex basis t chart l hl logp hg f := by
  obtain ⟨frame, y, w, hb', ker, marked, all⟩ :=
    actual_mixed_witness E T I (L := L) refs cd R dense tors powers a b₁ hb hind k₀ hk₀ units
      ex onto basis t chart l hl logp hg f hf zero imag himag flux seed cut
  refine ⟨frame, y, w, hb', ker, marked, ?_⟩
  intro d₀ index power K₁ C₁ hC₁ u T₁ A₁ C₂ hT₁ hu den₀ hd₀
  have result := all index power K₁ C₁ hC₁ u T₁ A₁ C₂ hT₁ hu den₀ hd₀
  intro ω expE u₀ v U σ point₀ mem k d b
  exact ⟨result.1, analytic_jet_tower E T I (L := L) (p := p) expE R u₀ v k index b d ω U σ
    point₀ mem power K₁ C₁ u T₁ A₁ C₂ den₀ result.2⟩

#print axioms analytic_witness
end Q484.OneEquation
