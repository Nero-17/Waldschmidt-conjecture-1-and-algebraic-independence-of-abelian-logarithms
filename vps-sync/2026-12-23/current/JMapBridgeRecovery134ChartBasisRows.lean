import JMapBridgeRecovery131MarkedUnitJoin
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

theorem recovery134ChartBasis {K : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) {n : ℕ} (C : E.parameters (Fin n)) (hc : E.goodParameters C) :
    ∃ bC : Basis (Fin n) K (lieSpace E.total E.origin),
      ∀ v i, Lie.eval E.total E.origin v (C.germ i) = bC.repr v i := by
  let d : lieSpace E.total E.origin →ₗ[K] (Fin n → K) :=
    LinearMap.pi (fun i => germDifferential E.total E.origin (C.germ i))
  let e : lieSpace E.total E.origin ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofBijective d hc.2
  refine ⟨(Pi.basisFun K (Fin n)).map e.symm,?_⟩
  intro v i
  exact (Pi.basisFun_repr K (Fin n) (e v) i).symm

/- Q484Recovery134.recovery134QuotientUnit, mixed-row call in
   recovery134AdaptedUnitLift (rows at lines 36–48 and its application
   after hdense). Use the original quotient basis, n,hgn,C,hc,log,hnorm
   there; project the marked disk clause of the resulting row and retain
   its measure clause for the same Z. The quotient restriction still uses
   the original adapted injection. Restore places bC from
   (all_places_measure_bases refs cd lgk flux seed height dimension torsion
   cor ball fw K p L hd A E hu).1 bC, fields bC from ninth16FullMixed
   with the same inputs and bC, and units from sixth14UnitCoordinates.
   The adapted chart and log come from E.adapted_chart and the normalized
   logarithm existence clause, respectively. No separate rows input. -/
theorem recovery134ChartBasisRows
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z}) (A : AbelianVariety K)
    (E : VectorExtension A) (hu : E.universal)
    {g : ℕ} (quotient : Basis (Fin g) K (lieSpace A.variety A.origin))
    (places : ∀ b : Basis (Fin (2*g)) K (lieSpace E.total E.origin),
      ∃ log : E.points →+ (Fin (2*g) → L),
        (∀ C : E.parameters (Fin (2*g)), E.goodParameters C →
          (∀ v i, Lie.eval E.total E.origin v (C.germ i) = b.repr v i) →
          E.normalizedLog p C log) ∧
        ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
          measuredCoordinates (K:=K) (2*g) (log x) ∧
        ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
        ∀ a : T → Kˣ, independentModP u a →
        ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
          measuredCoordinates (K:=K) (2*g + Fintype.card T)
            (Sum.elim (log x) (fun i => (f (a i)).toAdd)))
    (fields : ∀ b : Basis (Fin (2*g)) K (lieSpace E.total E.origin),
      ∃ log : E.points →+ (Fin (2*g) → L),
        (∀ C : E.parameters (Fin (2*g)), E.goodParameters C →
          (∀ v i, Lie.eval E.total E.origin v (C.germ i) = b.repr v i) →
          E.normalizedLog p C log) ∧
        ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
        ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
        ∀ a : T → Kˣ, independentModP u a →
        ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
        0 < 2*g + Fintype.card T →
        ∀ d r : ℕ, 1 ≤ d → 2 ≤ r → ∀ D : ℝ, criticalExponent (2*g + Fintype.card T) (d*r) < D →
        let z := Sum.elim (log x) (fun i => (f (a i)).toAdd)
        UniformFieldMeasure z r d D)
    (units : ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
        ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
        ∀ a : T → Kˣ, independentModP u a →
          ∃ y : T → Kˣ, (∀ i, ‖algebraMap K L (y i : K)‖ = 1) ∧
            (∀ i, f (y i) = f (a i)) ∧ independentModP u y) :
    ∀ n : ℕ, n = 2*g → ∀ C : E.parameters (Fin n), E.goodParameters C →
    ∀ log : E.points →+ (Fin n → L), E.normalizedLog p C log →
      ∃ bC : Basis (Fin n) K (lieSpace E.total E.origin),
        (∀ v i, Lie.eval E.total E.origin v (C.germ i) = bC.repr v i) ∧
        ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
        ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
        ∀ a : T → Kˣ, independentModP u a →
        ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
        0 < n + Fintype.card T →
        let z := Sum.elim (log x) (fun i => (f (a i)).toAdd)
        ∃ y : T → Kˣ, (∀ i, ‖algebraMap K L (y i : K)‖ = 1) ∧
          independentModP u y ∧ (∀ i, f (y i) = f (a i)) ∧
          (∀ disk : Fin n ⊕ T → AddSubgroup L, (∀ i, IsOpen (disk i : Set L)) →
            ∃ c : ℕ, 0 < c ∧ ∀ m : ℕ, c ∣ m →
              (∀ i, (m • z) i ∈ disk i) ∧
              (∀ j, (m • z) (Sum.inl j) = log (m • x) j) ∧
              (∀ i, (m • z) (Sum.inr i) = (f (y i ^ m)).toAdd)) ∧
          ∀ d r : ℕ, 1 ≤ d → 2 ≤ r → ∀ D : ℝ, criticalExponent (n + Fintype.card T) (d*r) < D →
            ExactHeightMeasure z (d*r) D ∧ UniformFieldMeasure z r d D := by
  have hg : finrank K (lieSpace A.variety A.origin) = g :=
    (Module.finrank_eq_card_basis quotient).trans (Fintype.card_fin _)
  subst g
  intro n hn
  subst n
  intro C hc log hlog
  obtain ⟨bC,evalC⟩ := recovery134ChartBasis E C hc
  obtain ⟨other,normalized,rows⟩ := recovery131MarkedUnitJoin K p L hd A E hu bC
    (places bC) (fields bC) units
  have same : other = log :=
    E.normalizedLog_unique p C other log (normalized C hc evalC) hlog
  subst other
  exact ⟨bC,evalC,rows⟩

#print axioms recovery134ChartBasis
#print axioms recovery134ChartBasisRows
end Q484.ReceivingFull
