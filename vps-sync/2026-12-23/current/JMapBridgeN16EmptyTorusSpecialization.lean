import Q484.QuantFull.PureMeasure
import Q484.QuantFull.UniformFieldMeasure
import Q484.Geometry.AllBasis
import Q484.Mixed.AbelianStatement

open Module CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Geometry Q484.Mixed Q484.Quant
open Q484.QuantTheta (UniformFieldMeasure uniformFieldMeasure)
attribute [local instance] VectorExtension.ambientTopology
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [hp : Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]

/-- Mixed conclusion of 131 or 134 at one point. The dimension used for
    positivity is n, while the degree threshold uses the lifted dimension N. -/
def n16MixedAt {n : ℕ} (N : ℕ) (z : Fin n → L) : Prop :=
  ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
  ∀ a : T → Kˣ, independentModP u a →
  ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
  0 < n + Fintype.card T →
  ∀ d r : ℕ, 1 ≤ d → 2 ≤ r → ∀ D : ℝ, criticalExponent (N + Fintype.card T) (d*r) < D →
  let Z := Sum.elim z (fun i => (f (a i)).toAdd)
  ∃ y : T → Kˣ, (∀ i, ‖algebraMap K L (y i : K)‖ = 1) ∧
    independentModP u y ∧ (∀ i, f (y i) = f (a i)) ∧
    ExactHeightMeasure Z (d*r) D ∧ UniformFieldMeasure Z r d D

private theorem n16EmptyRestriction {n N : ℕ} (z : Fin n → L)
    (mixed : n16MixedAt K p L N z) (hn : 0 < n) :
    (∀ r : ℕ, 2 ≤ r → ∀ D : ℝ, criticalExponent N r < D → ExactHeightMeasure z r D) ∧
    (∀ d r : ℕ, 1 ≤ d → 2 ≤ r → ∀ D : ℝ, criticalExponent N (d*r) < D →
      UniformFieldMeasure z r d D) := by
  letI : IsUltrametricDist L := (local_norm p L).1
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨f,hf,_⟩ := normalized_log_exists_unique (local_norm p L).2.2.1 (algebraMap K L)
  let u : Kˣ := Units.mk0 (p : K) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  let a : Empty → Kˣ := Empty.elim
  have ha : independentModP u a := by
    intro m _ _ _ _
    funext i
    exact Empty.elim i
  let e : Fin n ↪ Fin n ⊕ Empty := ⟨Sum.inl, Sum.inl_injective⟩
  have h := mixed Empty u rfl a ha f hf (by simpa using hn)
  have full (r : ℕ) (hr : 2 ≤ r) (D : ℝ) (hD : criticalExponent N r < D) :
      IntegralMeasure z r D := by
    obtain ⟨_,_,_,_,meas,_⟩ := h 1 r le_rfl hr D (by simpa using hD)
    rw [one_mul] at meas
    have hpos : 0 ≤ D := le_trans (by unfold criticalExponent; positivity) hD.le
    exact ((exactHeightMeasure_iff_integral hpos).mp meas).restrict e
  constructor
  · intro r hr D hD
    have hpos : 0 ≤ D := le_trans (by unfold criticalExponent; positivity) hD.le
    exact (exactHeightMeasure_iff_integral hpos).mpr (full r hr D hD)
  · intro d r hd hr D hD
    have hpos : 0 < D := lt_of_le_of_lt (by unfold criticalExponent; positivity) hD
    exact uniformFieldMeasure ((full (d*r) (hr.trans (Nat.le_mul_of_pos_left r hd)) D hD).toField hpos)

variable (dense : Dense {z : L | IsAlgebraic ℚ_[p] z}) (A : AbelianVariety K)
    (E : VectorExtension A) (hu : E.universal)

/- Q484Recovery129.recovery129Pure: replace mixed131 at the native16Pure
   call by recovery131Cond K p L dense A E hu b with its arithmetic inputs.
   The lifted-degree step used by eighth16FromLiftedDegree is performed in
   n16EmptyRestriction by applying toField at d*r after restriction. -/
include dense hu in
theorem n16EmptyTorusSpecialization :
    let g := finrank K (lieSpace A.variety A.origin)
    ∀ b : Basis (Fin (2*g)) K (lieSpace E.total E.origin),
    (∃ log : E.points →+ (Fin (2*g) → L),
      (∀ C : E.parameters (Fin (2*g)), E.goodParameters C →
        (∀ v i, Lie.eval E.total E.origin v (C.germ i) = b.repr v i) →
        E.normalizedLog p C log) ∧
      ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
        n16MixedAt K p L (2*g) (log x)) →
    ∃ log : E.points →+ (Fin (2*g) → L),
      (∀ C : E.parameters (Fin (2*g)), E.goodParameters C →
        (∀ v i, Lie.eval E.total E.origin v (C.germ i) = b.repr v i) →
        E.normalizedLog p C log) ∧
      ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) → 0 < g →
      (∀ r : ℕ, 2 ≤ r → ∀ D : ℝ, criticalExponent (2*g) r < D →
        ExactHeightMeasure (log x) r D) ∧
      (∀ d r : ℕ, 1 ≤ d → 2 ≤ r → ∀ D : ℝ, criticalExponent (2*g) (d*r) < D →
        UniformFieldMeasure (log x) r d D) := by
  intro g b mixed131
  obtain ⟨log,hn,hm⟩ := mixed131
  exact ⟨log,hn,fun x hx hg => n16EmptyRestriction K p L (log x) (hm x hx) (by omega)⟩

/- Recovery130.n16_pure_quotient_lifted: at the all_places_measure_bases
   projection supply mixed134 from recovery134QuotientUnit at b,x. Replace
   lift by the adapted chart and projected point of 134, with mixed AI from
   boundedDegreeMixedLogarithm on that chart (normalizedLog_unique).
   The inclusion j is used on this actual point before restriction. -/
include dense hu in
theorem n16EmptyTorusQuotient :
    let g := finrank K (lieSpace A.variety A.origin)
    ∀ b : Basis (Fin g) K (lieSpace A.variety A.origin),
    ∀ x : A.points, A.cyclicDense x → 0 < g →
    n16MixedAt K p L (2*g) (A.basisLog b p L x) →
    (∃ C : E.parameters (Fin (2*g)), E.goodParameters C ∧
      ∃ (j : Fin g ↪ Fin (2*g)) (log : E.points →+ (Fin (2*g) → L)),
        E.normalizedLog p C log ∧
        (∀ X, A.basisLog b p L (E.project (fieldSource K) X) = log X ∘ j) ∧
        ∃ X : E.points, E.project (fieldSource K) X = x ∧
        ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
        ∀ a : T → Kˣ, independentModP u a →
        ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
        AlgebraicIndependent K (Sum.elim (log X) (fun i => (f (a i)).toAdd))) →
    ∀ d r : ℕ, 1 ≤ d → 2 ≤ r → ∀ D : ℝ, criticalExponent (2*g) (d*r) < D →
    let z := A.basisLog b p L x
    AlgebraicIndependent K z ∧ ExactHeightMeasure z (d*r) D ∧ UniformFieldMeasure z r d D := by
  intro g b x hx hg mixed134 lift d r hd hr D hD
  letI : IsUltrametricDist L := (local_norm p L).1
  obtain ⟨C,hC,j,log,hn,hj,X,hX,ai⟩ := lift
  obtain ⟨f,hf,_⟩ := normalized_log_exists_unique (local_norm p L).2.2.1 (algebraMap K L)
  let u : Kˣ := Units.mk0 (p : K) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  let a : Empty → Kˣ := Empty.elim
  have ha : independentModP u a := fun _ _ _ _ _ => Subsingleton.elim _ _
  have h := ai Empty u rfl a ha f hf
  have bounds := n16EmptyRestriction K p L _ mixed134 hg
  refine ⟨?_,bounds.1 (d*r) (hr.trans (Nat.le_mul_of_pos_left r hd)) D hD,
    bounds.2 d r hd hr D hD⟩
  have proj := hj X
  rw [hX] at proj
  rw [proj]
  let leftEmb : Fin (2*g) ↪ Fin (2*g) ⊕ Empty := ⟨Sum.inl,Sum.inl_injective⟩
  exact (h.comp leftEmb leftEmb.injective).comp j j.injective

#print axioms n16EmptyTorusSpecialization
#print axioms n16EmptyTorusQuotient
end Q484.ReceivingFull
