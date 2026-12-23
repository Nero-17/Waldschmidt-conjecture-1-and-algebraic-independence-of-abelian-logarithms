import Q484.Geometry.LocalNorm
import Q484.QuantFull.MeasureRestriction
import Q484.QuantFull.MeasureStatement
import Q484.Mixed.AbelianStatement
import Q484.Geometry.AllBasis
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.QuantTheta
open Q484.Geometry Q484.Mixed Q484.Quant
attribute [local instance] VectorExtension.ambientTopology
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000

/- In Q484Recovery134.recovery134QuotientUnit at the mixed-row call,
   replace hπ and H by the two projections of boundedDegreeMixedLogarithm
   specialised to K,p,L,dense,A,E,hu (forget the measure in H).
   Discharge rows by the marked unit clause of recovery131MarkedUnitJoin
   for the basis dual to the actual adapted C, identifying its log by
   normalizedLog_unique. Pass the same indices and mark to Recovery135. -/
theorem recovery134AdaptedUnitLift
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
    (H : ∀ n (C : E.parameters (Fin n)), E.goodParameters C →
      ∃ log : E.points →+ (Fin n → L), E.normalizedLog p C log)
    (rows : ∀ n, n = 2*g → ∀ C : E.parameters (Fin n), E.goodParameters C →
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
          (∀ i, (m • Z) (Sum.inr i) = (logp (y i ^ m)).toAdd)) :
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
      ∀ disk : Fin n ⊕ T → AddSubgroup L, (∀ i, IsOpen (disk i : Set L)) →
      ∃ c : ℕ, 0 < c ∧ ∀ m : ℕ, c ∣ m →
        (∀ i, (m • Z) i ∈ disk i) ∧ (∀ i, (m • z) i ∈ disk (e i)) ∧
        (∀ t, (m • z) (Sum.inl t) = log (m • X) (j t)) ∧
        (∀ i, (m • z) (Sum.inr i) = (logp (y i ^ m)).toAdd) := by
  letI : IsUltrametricDist L := (local_norm p L).1
  obtain ⟨D,hd,ed⟩ := A.trivialExtension.basisChart b
  obtain ⟨n,C,j,h,hc,hpull⟩ := E.adapted_chart D hd
  let i := restrictPoints E.total (fieldPointArrow K L)
  let W := {y : E.ambientPoints L | y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U}
  have hw : IsOpen W := fieldPoint_domain_open (A := E.total) (L := L) C.U
  have hpoint (x : E.points) : i x ∈ W ↔ pointSupport E.total x.toMul ∈ C.U := by
    change x.toMul.left ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) ∈ C.U ↔
      x.toMul.left (⊥ : PrimeSpectrum K) ∈ C.U
    rw [Subsingleton.elim ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum K)]
  have hz : (0 : E.ambientPoints L) ∈ W := by
    rw [← map_zero i]
    exact (hpoint 0).mpr C.he
  obtain ⟨B,ho,hs⟩ := E.regular_open_subgroup_basis p L C hc W (hw.mem_nhds hz)
  let U := B.comap i
  have hu' : ∀ y : U, pointSupport E.total (y : E.points).toMul ∈ C.U :=
    fun y => (hpoint y).mp (hs y.property)
  have cover : ∀ x : E.points, ∃ m : ℕ, 0 < m ∧ m • x ∈ U := by
    intro x
    obtain ⟨m,hm,hx⟩ := E.cover_open_subgroup p B ho x
    refine ⟨m,hm,?_⟩
    change i (m • x) ∈ B
    rw [map_nsmul]
    exact hx
  obtain ⟨log,hnorm⟩ := H n C hc
  let π := E.project (fieldSource K)
  let f : E.points →+ (Fin g → L) := {
    toFun := fun x => log x ∘ j
    map_zero' := by funext i; simp
    map_add' := by intro x y; funext i; simp }
  have had := E.adapted_of_pull (L := L) C D j U h hpull hu'
  have hadapt : ∀ x : E.points, ∃ m : ℕ, 0 < m ∧ ∀ a : ℕ, 0 < a →
      ∀ᶠ k : ℕ in atTop, (E.parameterValues (L := L) C ((p^k) • ((a*m) • x))) ∘ j =
        A.parameterValues D (π ((p^k) • ((a*m) • x))) := by
    intro x
    obtain ⟨m,hm,hx⟩ := cover x
    refine ⟨m,hm,fun a _ => Eventually.of_forall fun k => ?_⟩
    have hm' : (p^k) • ((a*m) • x) ∈ U := by
      rw [mul_smul]
      exact U.nsmul_mem (U.nsmul_mem hx a) (p^k)
    exact had ⟨_,hm'⟩
  have hh : ∀ x, ParameterLimit (K := L) p (A.parameterValues D) (π x) (f x) :=
    fun x => parameterLimit_project p π j (E.parameterValues C) (A.parameterValues D)
      hadapt x (log x) (hnorm x)
  obtain ⟨r,hr,hlim⟩ := parameterLimit_descend p π hπ f (A.parameterValues D) hh
  have hgn : n = 2*g := by
    have hg : Module.finrank K (lieSpace A.variety A.origin) = g :=
      (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
    rw [← hg]
    exact dim.parameter_dimension E hu C hc
  have projected : ∀ X, A.basisLog b p L (π X) = log X ∘ j := by
    rw [A.normalizedLog_unique p D _ r (A.basisLog_normalized b p L D hd ed) hlim]
    exact hr
  obtain ⟨X,hX⟩ := hπ x₀
  have hdense : A.cyclicDense (E.project (fieldSource K) X) := by rw [hX]; exact hx₀
  obtain ⟨y,hy,hind,heq,mark⟩ := rows n hgn C hc log hnorm X hdense hp ha hl (by omega)
  refine ⟨n,hgn,C,hc,j,log,hnorm,projected,X,hX,y,hy,hind,heq,?_⟩
  intro z Z e
  have eq : ∀ i, z i = Z (e i) := by
    intro i
    cases i with
    | inl t =>
      change A.basisLog b p L x₀ t = log X (j t)
      rw [← hX]
      exact congrFun (projected X) t
    | inr t => rfl
  have scale (m : ℕ) (i : Fin g ⊕ T) : (m • z) i = (m • Z) (e i) :=
    congrArg (fun v : L => m • v) (eq i)
  refine ⟨eq,scale,?_⟩
  intro disk ho'
  obtain ⟨c,hc',hm⟩ := mark disk ho'
  refine ⟨c,hc',?_⟩
  intro m hcm
  obtain ⟨mem,left,right⟩ := hm m hcm
  exact ⟨mem,fun i => by rw [scale]; exact mem (e i),
    fun t => (scale m (.inl t)).trans (left (j t)),
    fun t => (scale m (.inr t)).trans (right t)⟩

#print axioms recovery134AdaptedUnitLift
end Q484.ReceivingFull
