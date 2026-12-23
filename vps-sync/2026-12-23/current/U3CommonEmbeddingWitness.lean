import ShiftU3Scale
import ShiftU3Division
import ShiftU3Labels
import Q484.Geometry.GlobalCover
import Q484.Spread.GroupExtension
import Q484.Main.ChartPeriods
import Q484.Division.Normalization
import Q484.HeightGrid.OrbitUnramified
import Q484.Readout.PeriodTensor
import Q484.Readout.MarkedFields

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.U3Common
open Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread Q484.Division Q484.Main

noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ}

abbrev Tangent [Algebra K ℂ] :=
  lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)

structure Periods [Algebra K ℂ] (R : E.points) (d : ℕ) where
  exp : Tangent E →+ fieldRows E.total ℂ
  onto : Function.Surjective exp
  analytic : Q484.Arch.complexExponential E exp
  e : (Fin d → ℂ) ≃ₗ[ℂ] Tangent E
  integral : ∀ z, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a
  u : Tangent E
  value : exp u = restrictPoints E.total (fieldPointArrow K ℂ) R

private theorem periods_exist [Algebra K ℂ] (R : E.points)
    (c : E.parameters (Fin n)) (hc : E.goodParameters c) (bost : bostPeriods E) :
    Nonempty (Periods E R n) := by
  obtain ⟨f, b, comp, _, onto, analytic, inc, _⟩ := chart_periods E c hc bost
  obtain ⟨e, he⟩ := period_basis_tensor f b comp inc
  obtain ⟨u, hu⟩ := onto (restrictPoints E.total (fieldPointArrow K ℂ) R)
  exact ⟨⟨f, onto, analytic, e, he, u, hu⟩⟩

variable (Ω : Type) [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosure K Ω]
    [IsAlgClosed Ω] [IsGalois K Ω]

def Compatible [Algebra K ℂ] (R : E.points) (D : Periods E R n)
    (N : ℕ) (L : IntermediateField K Ω) : Prop :=
  ∀ τ : L →ₐ[K] ℂ, ∃ _a : Algebra Ω ℂ, ∃ _h : IsScalarTower K Ω ℂ,
    (∀ z : L, algebraMap Ω ℂ (algebraMap L Ω z) = τ z) ∧
    ∃ (Q : fieldRows E.total L) (a : (Fin n → ZMod N) →+ fieldRows E.total L),
      N • towerPoints K L Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) R ∧
      towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total Q) =
        D.exp ((N : ℂ)⁻¹ • D.u) ∧
      (∀ v, towerPoints K Ω ℂ E.total (towerPoints K L Ω E.total (a v)) =
        periodValue (D.exp.comp D.e.toLinearMap.toAddMonoidHom) N v) ∧
      Function.Bijective (gridPoint Q a)

private theorem compatible_of_rows [Algebra K ℂ] (x : E.points) (m N : ℕ)
    (hN : 0 < N) (D : Periods E (m • x) n) (L : IntermediateField K Ω)
    (flat : A.MilneFiniteFlat)
    (div : ∃ q, N • towerPoints K L Ω E.total q =
      restrictPoints E.total (fieldPointArrow K Ω) (m • x))
    (rows : ∀ (j : ℕ) (Y : fieldRows E.total Ω),
      N • Y = j • restrictPoints E.total (fieldPointArrow K Ω) (m • x) →
      ∃ y, towerPoints K L Ω E.total y = Y) :
    Compatible E Ω (m • x) D N L := by
  intro τ
  letI : Algebra L ℂ := τ.toRingHom.toAlgebra
  letI : Algebra.IsAlgebraic L Ω := Algebra.IsAlgebraic.tower_top (K := K) L
  let ρ : Ω →ₐ[L] ℂ := IsAlgClosed.lift
  letI aΩ : Algebra Ω ℂ := ρ.toRingHom.toAlgebra
  have ext (z : L) : algebraMap Ω ℂ (algebraMap L Ω z) = τ z := ρ.commutes z
  letI hΩ : IsScalarTower K Ω ℂ := IsScalarTower.of_algebraMap_eq fun z => by
    rw [IsScalarTower.algebraMap_apply K L Ω z, ext, τ.commutes]
  have cover (y : fieldRows E.total Ω) (hy : N • y = 0) :
      ∃ t, towerPoints K L Ω E.total t = y :=
    rows 0 y (by rw [zero_smul, hy])
  have hu := D.value.trans (complexTower_extend Ω E (m • x)).symm
  obtain ⟨Q, a, hQ, hq, ha, bij, _⟩ :=
    u3Labels E x m N hN (towerPoints K Ω ℂ E.total) (complexTower_injective Ω E)
      D.e D.exp D.onto D.integral D.u hu cover
      (complex_torsion_of_milne Ω E flat N hN) div
  exact ⟨aΩ, hΩ, ext, Q, a, hQ, hq, ha, bij⟩

abbrev Family (R : E.points) (d : ℕ) :=
  ∀ σ : K →+* ℂ, letI := σ.toAlgebra; Periods E R d

def Level (R : E.points) (S : Finset ℕ) (D : Family E R n) (N : ℕ) : Prop :=
  ∃ L : IntermediateField K Ω, ∃ _nf : NumberField L,
    FiniteDimensional K L ∧ IsGalois K L ∧
    Module.finrank K L ≤ N ^ (n ^ 2 + n + 1) ∧
    unramifiedOutside K L (S ∪ N.primeFactors) ∧
    (Module.finrank ℚ L : ℝ) + Q484.Division.rootDiscr L ≤
      divisionBoundConstant K S * (N : ℝ) ^ (n ^ 2 + n + 1 + 1) ∧
    (∀ z : Ω, z ^ N = 1 → z ∈ L) ∧
    ∀ σ : K →+* ℂ, letI := σ.toAlgebra; Compatible E Ω R (D σ) N L

private theorem common_level (x : E.points) (m : ℕ) (hm : 0 < m)
    (flat : A.MilneFiniteFlat) (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (good : milneMarkedField (A := A) Ω (E.project _ (m • x)) S)
    (D : Family E (m • x) n) (N : ℕ) (hN : 0 < N) :
    Level E Ω (m • x) S D N := by
  let σ₀ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  letI : Algebra K ℂ := σ₀.toRingHom.toAlgebra
  let ρ : Ω →ₐ[K] ℂ := IsAlgClosed.lift
  letI : Algebra Ω ℂ := ρ.toRingHom.toAlgebra
  letI : IsScalarTower K Ω ℂ := IsScalarTower.of_algebraMap_eq fun z => (ρ.commutes z).symm
  let d : Periods E (m • x) n := D σ₀.toRingHom
  obtain ⟨_, _, L, nf, gal, deg, ram, disc, roots, div, rows⟩ :=
    u3Division Ω E x m N hm hN flat S hS good (Q484.Height.orbit_all_different_bound K)
      d.e d.exp d.onto d.integral
  letI : NumberField L := nf
  have fin : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  rw [Fintype.card_fin] at deg disc
  refine ⟨L, nf, fin, gal, deg, ram, disc, roots, ?_⟩
  intro σ
  letI : Algebra K ℂ := σ.toAlgebra
  exact compatible_of_rows E Ω x m N hN (D σ) L flat div rows

theorem commonEmbeddingWitness
    (univ : (baseChangeExtension Ω E).universal)
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra;
             (baseChangeExtension Ω E).universal → bostPeriods E)
    (flat : A.MilneFiniteFlat) (model : milneGoodModel A)
    (norm : milneNormalization Ω A)
    (c : E.parameters (Fin n)) (hc : E.goodParameters c) (x : E.points)
    {F : Type} [NontriviallyNormedField F] [CharZero F] [Algebra K F]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] [CompleteSpace F]
    {J : Type} [Finite J] (W : J → Set (Fin n → F)) (hW : ∀ j, W j ∈ 𝓝 0) :
    ∃ (log : E.points →+ (Fin n → F)) (m : ℕ) (S : Finset ℕ)
      (D : Family E (m • x) n),
      E.normalizedLog p c log ∧ 0 < m ∧ (∀ j, log (m • x) ∈ W j) ∧
      log x = (m : F)⁻¹ • log (m • x) ∧ (∀ q ∈ S, Nat.Prime q) ∧
      ∀ N : ℕ, 0 < N → Level E Ω (m • x) S D N := by
  classical
  obtain ⟨log, hn, _⟩ := E.exists_unique_normalizedLog (L := F) p c hc
  obtain ⟨_, _, _, _, _, m, hm, hw, _, back⟩ :=
    E.u3Scale c hc p log hn x W hW
  obtain ⟨S, hS, allP⟩ := milneMarkedField_of_normalization Ω A model norm
  let D : Family E (m • x) n := fun σ => by
    letI : Algebra K ℂ := σ.toAlgebra
    exact Classical.choice (periods_exist E (m • x) c hc (bost σ univ))
  exact ⟨log, m, S, D, hn, hm, hw, back, hS,
    common_level E Ω x m hm flat S hS (allP _) D⟩

#print axioms commonEmbeddingWitness
end
end Q484.U3Common
