import JMapHeightN15Mark
import Q484.Geometry.LocalNorm
import Q484.Geometry.BasisChart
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

private theorem recovery131Disk {I : Type} [Finite I]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L]
    [NormedAlgebra ℚ_[p] L] (z : I → L)
    (disk : I → AddSubgroup L) (ho : ∀ i, IsOpen (disk i : Set L)) :
    ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, c ∣ n → ∀ i, n • z i ∈ disk i := by
  have choice (i : I) : ∃ n : ℕ, 0 < n ∧ n • z i ∈ disk i := by
    have small : ‖(p : L)‖ < 1 := (local_norm p L).2.2.1
    have conv : Tendsto (fun k : ℕ => (p : L) ^ k * z i) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one small).mul_const (z i)
    obtain ⟨k,hk⟩ := (conv.eventually ((ho i).eventually_mem (disk i).zero_mem)).exists
    refine ⟨p ^ k, pow_pos (Fact.out : p.Prime).pos k, ?_⟩
    rw [nsmul_eq_mul, Nat.cast_pow]
    exact hk
  obtain ⟨c,hc,mem⟩ := Q484.Mixed.n15Mark z disk choice
  exact ⟨c,hc,fun n hn i => (mem i).2 n hn⟩

/- Conditional bridge into Q484Recovery131.recovery131Cond at the original
   basis b. Discharge these parameters when restoring the source calls.
   L69–70 places ← (all_places_measure_bases refs cd lgk flux seed height
     dimension torsion cor ball fw K p L hd A E hu).1 b
   L71–72 fields ← ninth16FullMixed refs cd lgk flux seed height dimension
     torsion cor ball fw K p L hd A E hu b
   L82 units ← fun T _ u hp f hf a ha =>
     Q484.Rank.sixth14UnitCoordinates p u hp f hf a ha
   Recheck the restored declaration before use at 134/129 or N15MarkedJoint.
   The two log witnesses are identified below using the actual basis chart. -/
theorem recovery131MarkedUnitJoin
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z}) (A : AbelianVariety K)
    (E : VectorExtension A) (hu : E.universal) :
    let g := finrank K (lieSpace A.variety A.origin)
    ∀ b : Basis (Fin (2*g)) K (lieSpace E.total E.origin),
    ∀ (places :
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
      (fields :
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
            (∀ i, f (y i) = f (a i)) ∧ independentModP u y),
      ∃ log : E.points →+ (Fin (2*g) → L),
        (∀ C : E.parameters (Fin (2*g)), E.goodParameters C →
          (∀ v i, Lie.eval E.total E.origin v (C.germ i) = b.repr v i) →
          E.normalizedLog p C log) ∧
        ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
        ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
        ∀ a : T → Kˣ, independentModP u a →
        ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
        0 < 2*g + Fintype.card T →
        let z := Sum.elim (log x) (fun i => (f (a i)).toAdd)
        ∃ y : T → Kˣ, (∀ i, ‖algebraMap K L (y i : K)‖ = 1) ∧
          independentModP u y ∧ (∀ i, f (y i) = f (a i)) ∧
          (∀ disk : Fin (2*g) ⊕ T → AddSubgroup L, (∀ i, IsOpen (disk i : Set L)) →
            ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, c ∣ n →
              (∀ i, (n • z) i ∈ disk i) ∧
              (∀ j, (n • z) (Sum.inl j) = log (n • x) j) ∧
              (∀ i, (n • z) (Sum.inr i) = (f (y i ^ n)).toAdd)) ∧
          ∀ d r : ℕ, 1 ≤ d → 2 ≤ r → ∀ D : ℝ, criticalExponent (2*g + Fintype.card T) (d*r) < D →
            ExactHeightMeasure z (d*r) D ∧ UniformFieldMeasure z r d D := by
  intro g b places fields units
  letI : IsUltrametricDist L := (local_norm p L).1
  obtain ⟨log,hn,h⟩ := places
  obtain ⟨logField,hField,hnum⟩ := fields
  obtain ⟨C,hC,ec⟩ := E.basisChart b
  have same : logField = log :=
    E.normalizedLog_unique p C logField log (hField C hC ec) (hn C hC ec)
  subst logField
  refine ⟨log,hn,?_⟩
  intro x hx T _ u hp a ha f hf hpos z
  obtain ⟨y,hy,heq,hind⟩ := units T u hp f hf a ha
  refine ⟨y,hy,hind,heq,?_,?_⟩
  · intro disk ho
    obtain ⟨c,hc,mem⟩ := recovery131Disk p L z disk ho
    refine ⟨c,hc,?_⟩
    intro n hn'
    refine ⟨fun i => mem n hn' i, ?_, ?_⟩
    · intro j
      rw [map_nsmul] <;> rfl
    · intro i
      rw [map_pow, heq i] <;> rfl
  intro d r hdeg hr D hD
  letI : Nonempty (Fin (2*g) ⊕ T) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact hpos)
  have hz : z = Sum.elim (log x) (fun i => (f (y i)).toAdd) := by
    funext i
    cases i with
    | inl j => rfl
    | inr j => exact congrArg Multiplicative.toAdd (heq j).symm
  rw [hz]
  have integerMeasure := (((h x hx).2 T u hp y hind f hf).2 inferInstance).1
  have hdr : 2 ≤ d*r := hr.trans (by simpa only [one_mul] using Nat.mul_le_mul_right r hdeg)
  exact ⟨integerMeasure (d*r) hdr D hD,
    hnum x hx T u hp y hind f hf hpos d r hdeg hr D hD⟩
#print axioms recovery131MarkedUnitJoin
end Q484.ReceivingFull
