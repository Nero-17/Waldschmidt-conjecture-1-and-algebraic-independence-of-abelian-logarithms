import JActualEighth16
import Q484.QuantFull.AllPlacesBoundedDegree
open Module
open Q484.Signed Q484.OneEquation NumberField IsDedekindDomain
open Q484.QuantTheta
open NormedSpace
open Q484.Projection.ProjectiveChart
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.ReceivingFull Q484.ChartPhysical Q484.Stopping Q484.FourierCut
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false


open Q484.Mixed Q484.General

open Q484.Projection Q484.AddChange Filter Topology
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology

open scoped TensorProduct
open Q484.Perimeter Q484.Spectral

set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
open Q484.Quant
def allSubfamilyMeasure133 {Idx M : Type} [NormedField M] (z : Idx → M) (r d : ℕ) (E : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (α : Type) [Nonempty α] (e : α ↪ Idx),
    ∀ {K : Type} [Field K] [NumberField K] (σ : K →+* M), Module.finrank ℚ K ≤ d →
    ∀ (f : MvPolynomial α K) (H : ℝ), f ≠ 0 → f.totalDegree ≤ r → 2 ≤ H →
      (∀ m ∈ f.support, WeilHeightLE (f.coeff m) H d) →
      0 < ‖eval (z ∘ e) (MvPolynomial.map σ f)‖ ∧
      -Real.log ‖eval (z ∘ e) (MvPolynomial.map σ f)‖ ≤ (2 : ℝ) ^ (A * Real.log H ^ E)

theorem uniformSubfamily133 {Idx M : Type} [NormedField M] {z : Idx → M} {r d : ℕ} {E : ℝ}
    (h : UniformFieldMeasure z r d E) : allSubfamilyMeasure133 z r d E := by
  classical
  obtain ⟨A,hA,bound⟩ := h
  refine ⟨A,hA,?_⟩
  intro α _ e K _ _ σ hd f H hf hdeg hH hc
  have hne : rename e f ≠ 0 := by
    intro he
    exact hf (rename_injective (R := K) e e.injective (he.trans (map_zero _).symm))
  have hheight : ∀ m ∈ (rename e f).support, WeilHeightLE ((rename e f).coeff m) H d := by
    intro m hm
    obtain ⟨a,rfl,_⟩ := coeff_rename_ne_zero e f m (MvPolynomial.mem_support_iff.mp hm)
    rw [coeff_rename_mapDomain e e.injective]
    apply hc
    rw [MvPolynomial.mem_support_iff]
    simpa only [coeff_rename_mapDomain e e.injective] using MvPolynomial.mem_support_iff.mp hm
  have heval : eval z (MvPolynomial.map σ (rename e f)) =
      eval (z ∘ e) (MvPolynomial.map σ f) := by
    rw [map_rename, eval_rename]
  have hb := bound σ hd _ H hne ((totalDegree_rename_le _ _).trans hdeg) hH hheight
  rw [heval] at hb
  exact hb

theorem recovery133QuotientMixed (refs : MixedArithmeticReferences) (cd : productKummerLower) (lgk : LGKTheoremOne)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (height : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), SymmetricHeight A)
    (dimension : ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
      [Algebra.IsAlgebraic ℚ Ω] (A : AbelianVariety Ω), Q484.Rank.BostDimension A)
    (torsion : ∀ (K : Type) [Field K] [NumberField K] (L : Type) [Field L]
      [CharZero L] [IsAlgClosed L], powerTorsionSource K L)
    (cor : corpetModel)
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)
    (fw : ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
      (E : VectorExtension A) {r : ℕ} (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb]
      (i : Fin r) (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i)), Q484.ChartFull.characterSection84 E emb i q)

    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z}) (A : AbelianVariety K)
    (E : VectorExtension A) (hu : E.universal) :
    let g := finrank K (lieSpace A.variety A.origin)
    ∀ b : Basis (Fin g) K (lieSpace A.variety A.origin),
    ∀ x : A.points, A.cyclicDense x →
    ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
    ∀ a : T → Kˣ, independentModP u a →
    ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
    0 < g + Fintype.card T →
    ∀ d r : ℕ, 1 ≤ d → 2 ≤ r → ∀ D : ℝ, criticalExponent (2*g + Fintype.card T) (d*r) < D →
    let z := Sum.elim (A.basisLog b p L x) (fun i => (f (a i)).toAdd)
    ExactHeightMeasure z (d*r) D ∧ allSubfamilyMeasure133 z r d D := by
  intro g b x hx T _ u hp a ha f hf hpos d r hdeg hr D hD
  obtain ⟨hinteger,hfield⟩ := eighth16QuotientMixed refs cd lgk flux seed height dimension torsion cor ball fw K p L hd A E hu b x hx T u hp a ha f hf hpos d r hdeg hr D hD
  exact ⟨hinteger,uniformSubfamily133 hfield⟩
end Q484.ReceivingFull
