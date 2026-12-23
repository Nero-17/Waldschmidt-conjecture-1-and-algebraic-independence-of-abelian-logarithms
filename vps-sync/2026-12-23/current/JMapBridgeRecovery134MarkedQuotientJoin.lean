import JMapBridgeRecovery134AdaptedUnitLift
import JMapBridgeRecovery134ChartBasisRows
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

/- Q484Recovery134.recovery134QuotientUnit 的混合行调用接到 131，再把同一
   j、X、log 及标记传给 135。hπ、places 由 all_places_measure_bases 的投影提供，
   fields 用 ninth16FullMixed，units 用 sixth14UnitCoordinates，dim 用原 Bost 维数输入。
   H 和 rows 在此消去。第二次取行只使用 Z 的测度，第一次的 y 和 c 原样保留。 -/
theorem recovery134MarkedQuotientJoin
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z}) (A : AbelianVariety K)
    (E : VectorExtension A) (hu : E.universal) (dim : Q484.Rank.BostDimension A)
    {g : ℕ} (b : Module.Basis (Fin g) K (lieSpace A.variety A.origin))
    (x₀ : A.points) (hx₀ : A.cyclicDense x₀)
    (T : Type) [Fintype T] (u : Kˣ) (hp : (u : K) = p)
    (a : T → Kˣ) (ha : independentModP u a)
    (logp : Kˣ →* Multiplicative L) (hl : NormalizedLog p (algebraMap K L) logp)
    (hpos : 0 < g + Fintype.card T)
    (hπ : Function.Surjective (E.project (fieldSource K)))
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
    ∃ n : ℕ, n = 2*g ∧ ∃ C : E.parameters (Fin n), E.goodParameters C ∧
    ∃ (j : Fin g ↪ Fin n) (log : E.points →+ (Fin n → L)), E.normalizedLog p C log ∧
      (∀ X, A.basisLog b p L (E.project (fieldSource K) X) = log X ∘ j) ∧
      ∃ X : E.points, E.project (fieldSource K) X = x₀ ∧
      ∃ y : T → Kˣ, (∀ i, ‖algebraMap K L (y i : K)‖ = 1) ∧ independentModP u y ∧
      (∀ i, logp (y i) = logp (a i)) ∧
      let z := Sum.elim (A.basisLog b p L x₀) (fun i => (logp (a i)).toAdd)
      let Z := Sum.elim (log X) (fun i => (logp (a i)).toAdd)
      let e : Fin g ⊕ T → Fin n ⊕ T := Sum.map j id
      (∀ i, z i = Z (e i)) ∧ (∀ m : ℕ, ∀ i, (m • z) i = (m • Z) (e i)) ∧
      (∀ disk : Fin n ⊕ T → AddSubgroup L, (∀ i, IsOpen (disk i : Set L)) →
      ∃ c : ℕ, 0 < c ∧ ∀ m : ℕ, c ∣ m →
        (∀ i, (m • Z) i ∈ disk i) ∧ (∀ i, (m • z) i ∈ disk (e i)) ∧
        (∀ t, (m • z) (Sum.inl t) = log (m • X) (j t)) ∧
        (∀ i, (m • z) (Sum.inr i) = (logp (y i ^ m)).toAdd)) ∧
      ∀ d r : ℕ, 1 ≤ d → 2 ≤ r → ∀ D : ℝ, criticalExponent (2*g + Fintype.card T) (d*r) < D →
        ExactHeightMeasure Z (d*r) D ∧ UniformFieldMeasure Z r d D ∧
        ExactHeightMeasure z (d*r) D ∧ UniformFieldMeasure z r d D := by
  letI : IsUltrametricDist L := (local_norm p L).1
  have H : ∀ n (C : E.parameters (Fin n)), E.goodParameters C →
      ∃ log : E.points →+ (Fin n → L), E.normalizedLog p C log := by
    intro n C hc
    have hg : finrank K (lieSpace A.variety A.origin) = g :=
      (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
    have hn : n = 2*g := by
      rw [← hg]
      exact dim.parameter_dimension E hu C hc
    subst n
    obtain ⟨bC,ev⟩ := recovery134ChartBasis E C hc
    obtain ⟨log,norm,_⟩ := places bC
    exact ⟨log,norm C hc ev⟩
  have full := recovery134ChartBasisRows K p L dense A E hu b places fields units
  have rows : ∀ n, n = 2*g → ∀ C : E.parameters (Fin n), E.goodParameters C →
      ∀ log : E.points →+ (Fin n → L), E.normalizedLog p C log →
      ∀ X : E.points, A.cyclicDense (E.project (fieldSource K) X) →
      (u : K) = p → independentModP u a → NormalizedLog p (algebraMap K L) logp →
      0 < n + Fintype.card T →
      let Z := Sum.elim (log X) (fun i => (logp (a i)).toAdd)
      ∃ y : T → Kˣ, (∀ i, ‖algebraMap K L (y i : K)‖ = 1) ∧ independentModP u y ∧
        (∀ i, logp (y i) = logp (a i)) ∧
        ∀ disk : Fin n ⊕ T → AddSubgroup L, (∀ i, IsOpen (disk i : Set L)) →
        ∃ c : ℕ, 0 < c ∧ ∀ m : ℕ, c ∣ m →
          (∀ i, (m • Z) i ∈ disk i) ∧
          (∀ j, (m • Z) (Sum.inl j) = log (m • X) j) ∧
          (∀ i, (m • Z) (Sum.inr i) = (logp (y i ^ m)).toAdd) := by
    intro n hn C hc log hlog X hX hp' ha' hl' hbig
    obtain ⟨_,_,row⟩ := full n hn C hc log hlog
    obtain ⟨y,hy,hi,he,mark,_⟩ := row X hX T u hp' a ha' logp hl' hbig
    exact ⟨y,hy,hi,he,mark⟩
  obtain ⟨n,hn,C,hc,j,log,hlog,proj,X,hX,y,hy,hi,he,eq,scale,mark⟩ :=
    recovery134AdaptedUnitLift K p L dense A E hu dim b x₀ hx₀ T u hp a ha logp hl hpos hπ H rows
  refine ⟨n,hn,C,hc,j,log,hlog,proj,X,hX,y,hy,hi,he,?_⟩
  intro z Z e
  refine ⟨eq,scale,mark,?_⟩
  have hdense : A.cyclicDense (E.project (fieldSource K) X) := by rw [hX]; exact hx₀
  obtain ⟨_,_,row⟩ := full n hn C hc log hlog
  obtain ⟨_,_,_,_,_,measure⟩ := row X hdense T u hp a ha logp hl (by omega)
  have hinj : Function.Injective e := by
    intro s t h
    cases s <;> cases t <;> simp [e, j.injective.eq_iff] at h ⊢
    all_goals exact h
  have same : z = Z ∘ e := funext eq
  letI : Nonempty (Fin g ⊕ T) := Fintype.card_pos_iff.mp (by simpa using hpos)
  intro d r hd hr D hD
  rw [← hn] at hD
  have hposD : 0 < D := lt_of_le_of_lt (by unfold criticalExponent; positivity) hD
  obtain ⟨hI,hF⟩ := measure d r hd hr D hD
  have integral : IntegralMeasure Z (d*r) D := (exactHeightMeasure_iff_integral hposD.le).mp hI
  refine ⟨hI,hF,?_⟩
  rw [same]
  exact ⟨(exactHeightMeasure_iff_integral hposD.le).mpr (integral.restrict ⟨e,hinj⟩),
    integral.restrictUniform ⟨e,hinj⟩ hposD⟩

#print axioms recovery134MarkedQuotientJoin
end Q484.ReceivingFull
