import Q484.Geometry.LocalNorm
import Q484.QuantFull.MeasureRestriction
import Q484.QuantFull.MeasureStatement
import Q484.Mixed.AbelianStatement
import Q484.Geometry.AllBasis
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.Geometry Q484.Mixed Q484.Quant
attribute [local instance] VectorExtension.ambientTopology
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000

/-- Restriction to quotient coordinates keeps the exponent of the full lifted tuple. -/
theorem quotientMeasureBasis (universal : boundedDegreeMixedLogarithm)
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z}) (A : AbelianVariety K)
    (E : VectorExtension A) (hu : E.universal) (dim : Q484.Rank.BostDimension A)
    {g : ℕ} (b : Module.Basis (Fin g) K (lieSpace A.variety A.origin)) :
    ∀ x : A.points, A.cyclicDense x →
      ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
        ∀ a : T → Kˣ, independentModP u a →
          ∀ l : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) l →
            let z := Sum.elim (A.basisLog b p L x) (fun i => (l (a i)).toAdd)
            AlgebraicIndependent K z ∧ (0 < g + Fintype.card T →
              (∀ r : ℕ, 2 ≤ r → ∀ D : ℝ, criticalExponent (2*g + Fintype.card T) r < D →
                ExactHeightMeasure z r D) ∧
              (∀ d₀ : ℕ, 1 ≤ d₀ → ∀ r : ℕ, 2 ≤ r → ∀ D : ℝ,
                criticalExponent (2*g + Fintype.card T) (d₀*r) < D → UniformFieldMeasure z r d₀ D)) := by
  letI : IsUltrametricDist L := (local_norm p L).1
  obtain ⟨D,hd,ed⟩ := A.trivialExtension.basisChart b
  obtain ⟨hπ,H⟩ := universal K p L dense A E hu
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
  obtain ⟨log,hnorm,hind⟩ := H n C hc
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
  rw [A.normalizedLog_unique p D _ r (A.basisLog_normalized b p L D hd ed) hlim]
  intro y hy
  obtain ⟨x,rfl⟩ := hπ y
  rw [hr]
  intro T _ u hu' a ha l hl z
  dsimp only [z]
  let e : Fin g ⊕ T → Fin n ⊕ T := Sum.map j id
  have hinj : Function.Injective e := by
    intro s t he
    cases s <;> cases t <;> simp [e, j.injective.eq_iff] at he ⊢
    all_goals exact he
  have eq : Sum.elim (f x) (fun i => (l (a i)).toAdd) =
      Sum.elim (log x) (fun i => (l (a i)).toAdd) ∘ e := by
    funext z
    cases z <;> rfl
  rw [eq]
  obtain ⟨hI,hM⟩ := hind x hy T u hu' a ha l hl
  refine ⟨hI.comp e hinj,?_⟩
  intro hpos
  have hgn : n = 2*g := by
    have hg : Module.finrank K (lieSpace A.variety A.origin) = g :=
      (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
    rw [← hg]
    exact dim.parameter_dimension E hu C hc
  have hbig : 0 < n + Fintype.card T := by omega
  have hfull := (hM hbig).1
  letI : Nonempty (Fin g ⊕ T) := Fintype.card_pos_iff.mp (by simpa using hpos)
  constructor
  · intro r hr D he
    rw [← hgn] at he
    have hD : 0 ≤ D := le_trans (by unfold criticalExponent; positivity) he.le
    exact (exactHeightMeasure_iff_integral hD).mpr
      (((exactHeightMeasure_iff_integral hD).mp (hfull r hr D he)).restrict ⟨e,hinj⟩)
  · intro d₀ hd₀ r hr D he
    rw [← hgn] at he
    have hD : 0 < D := lt_of_le_of_lt (by unfold criticalExponent; positivity) he
    have hdr : 2 ≤ d₀*r := hr.trans (Nat.le_mul_of_pos_left r hd₀)
    exact ((exactHeightMeasure_iff_integral hD.le).mp (hfull _ hdr D he)).restrictUniform ⟨e,hinj⟩ hD

#print axioms quotientMeasureBasis
end Q484.QuantTheta
