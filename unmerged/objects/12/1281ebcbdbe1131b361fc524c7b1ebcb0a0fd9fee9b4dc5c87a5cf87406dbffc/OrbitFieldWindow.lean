import Q484.CMGrid25.OrbitParameters
import Q484.HeightGrid.OrbitFieldCharts
import Q484.Height.MarkedChoice
import Q484.HeightGrid.OrbitField
import Q484.HeightGrid.OrbitCharts
import Q484.Height.ColumnField
import Q484.Upper.Tower
import Q484.Height.ColumnPool
open Filter Q484.Criterion Q484.Scales Q484.Main
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction

variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K] [NumberField K] [Field L] [Algebra K L] 
   [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  (W : WeierstrassCurve.Affine K)
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
  (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
  (ha₀ : ∀ m : ℕ, m ≠ 0 → Nat.card (killedBy m (Point (W.baseChange L))) = m ^ 2)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => algebraicBettiBasis W L exp Λ hexp hinj exactness
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))

local instance fieldWindowFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem markedStage_stable_of_window_field (e n : ℤ) (hn : n ≠ 0)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (PairIndex I → Additive Lˣ) →+ ExtPts) (π : ExtPts →+ (I → El))
    (hi : Function.Injective i) (hπ : Function.Surjective π)
    (hex : ∀ y, π y = 0 ↔ ∃ z, i z = y)
    (div : ∀ m : ℕ, 0 < m → Function.Surjective (fun a : El => m • a))
    (b₀ : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ El)
    (hb₀ : ∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) y, b₀ (g • y) = g • b₀ y)
    (r₀ : ℕ) (w : Col I (PairIndex I) → ℂ) (d : ℕ) {b : ℕ} (hb : 0 < b)
    (j : ℕ → ℕ) (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (stop : ∀ᶠ t in atTop, markStopped r₀ d w (cutoff b t) (level b d t) (j t))
    (hpool : ∀ᶠ t in atTop, pool t = primeWindowSet (window b t (j t)))
    [Algebra.IsAlgebraic K L] [CharZero L]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]
    (ground : ℕ → IntermediateField K L) [∀ t, FiniteDimensional K (ground t)]
    {seq q : ℕ → ℕ} (scale : Q484.Scales.PaperScale seq (fun t => degree b t (j t)))
    {k₁ width : ℕ} (hk : 2 ≤ k₁) (hw : 0 < width)
    {C₀ E₀ T₀ E₁ : ℝ} (hC₀ : 1 ≤ C₀)
    (hT₀ : C₀+1 < T₀) (hE₀ : C₀ ≤ E₀) (hE₁ : 2 ≤ E₁)
    (fieldC : ℝ) (fieldE size : ℕ) [∀ t, NeZero ((seq t ^ k₁))]
    (hq : ∀ t, q t ∣ (seq t ^ k₁)) (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ (seq t ^ k₁))
    (base : MarkWord I (PairIndex I) (2*r₀))

    (image : ∀ᶠ l : Nat.Primes in cofinite,
      let r := restrictPoints G (fieldPointArrow K L) R
      ∃ (q : ExtPts) (d : killedBy l.val ExtPts ≃+ TorsionCoords I l.val)
        (hs : l.val • (n • q) = n • r)
        (base : ∀ g : weierstrassKernel W L l.val, g • (n • r) = n • r),
      (∀ z, (d z).1 = coordinateKilledBy l.val I (BaseCoord l.val l.property.ne_zero (ha₀ _ l.property.ne_zero))
        (torsionProjection l.val π z)) ∧
      (∀ w, d (torsionProjection l.val i w) = (0,coordinateKilledBy l.val (PairIndex I)
        (bettiRoot l.val (canonicalRoot L l.val l.property.ne_zero)
          (canonicalRoot_primitive L l.val l.property.ne_zero)) w)) ∧
      ∀ u c, ∃ g₀ : weierstrassKernel W L l.val, ∀ z, withPureCopies
        (markedInBasis l.val (n • r) base (mOneBasis l.val (n • r) (n • q) hs d)) g₀ z =
          heisenberg (e : ZMod l.val) (n : ZMod l.val) u c z)
    {a : ℝ} (ha : 1 / (b : ℝ) ≤ a) :
    ∃ (fields : ℕ → IntermediateField K L)
      (fin : ∀ t, FiniteDimensional K (fields t))
      (normal : ∀ t, Normal K (fields t)),
    (∀ t, ground t ≤ fields t) ∧
    let M := fun t => ↥(fields t)
    letI : ∀ t, NumberField (M t) := fun t => towerNumberField K (M t)
    letI : ∀ t, IsGalois K (M t) := fun t => towerGalois K (M t)
    letI : ∀ t, Fintype (M t ≃ₐ[K] M t) := fun t => Fintype.ofFinite _
    ∃ (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
      (hQ : ∀ t, (seq t ^ k₁) • Q t = restrictPoints G (fieldPointArrow K (M t)) R)
      (β : ∀ t, killedBy ((seq t ^ k₁)) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod ((seq t ^ k₁)) × ZMod ((seq t ^ k₁)))
      (basis : ∀ t, killedBy ((seq t ^ k₁)) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I ((seq t ^ k₁))),
    let σ := fun t => wordRepresentation (2*r₀)
      (columnProduct (columnLinear ((seq t ^ k₁)) (restrictPoints G (fieldPointArrow K (M t)) R)
        (Q t) (hQ t) (fun g : M t ≃ₐ[K] M t => smul_extendPoints g R) (basis t))
        (pureRepresentation ((seq t ^ k₁)) (β t)))
    let F := fun t => stageForms (symmetryForms (Col I (PairIndex I)) (2*r₀)) (pureCoordinates (2*r₀) w)
      (cutoff b t) (stageError d (level b d t)) (j t)
    let W := fun t (p : ↥(pool t)) => reducedEquationLattice p.val (F t)
    ∀ (B : ∀ t, ∀ p : ↥(pool t), Submodule (ZMod p.val) (MarkWord I (PairIndex I) (2*r₀) → ZMod p.val))
      [∀ t, ∀ p : ↥(pool t), Fintype (B t p →ₗ[ZMod p.val] W t p)]
      (h : ∀ t, ∀ p : ↥(pool t), IsCompl (W t p) (B t p)),
      (∀ᶠ t in atTop, ∀ z : ∀ p : ↥(pool t), B t p →ₗ[ZMod p.val] W t p,
        OrbitCharts k₁ width a C₀ E₀ T₀ E₁ fieldC fieldE size (seq t) (degree b t (j t))
          base (pool t) (hq t) (hd t) (F t) (B t) (h t)
          (σ t) (count b t (j t)) (window b t (j t)) z) →
      ∀ᶠ t in atTop, ∀ u₀ c₀, ∀ v ∈ markedStage r₀ w (cutoff b t) (stageError d (level b d t)) (j t),
        tensorAction (2*r₀) (markMatrix (fun j : PairIndex I => j.val.1) (fun j => j.val.2) (e:ℂ) (n:ℂ) u₀ c₀) v ∈
          markedStage r₀ w (cutoff b t) (stageError d (level b d t)) (j t) := by
  have hj : ∀ᶠ t in atTop, j t < d := stop.mono fun _ h => h.1
  obtain ⟨u, x, hH, hp, many, hy, hD, bounds, budget⟩ :=
    orbit_window_parameters hb hj pool hpool (Fintype.card (MarkWord I (PairIndex I) (2*r₀))+1) ha
  have haPos : 0 < a := lt_of_lt_of_le (by positivity) ha
  exact markedStage_stable_of_charts W exp Λ hexp hinj exactness ha₀ G B e n hn R i π hi hπ
    hex div b₀ hb₀ r₀ w (cutoff b) (fun t => stageError d (level b d t))
    j (fun t => count b t (j t)) pool hH hp many ground scale hk hw hC₀ hT₀ hE₀ hE₁
    fieldC fieldE size hq hd base image (fun t => window b t (j t)) hy
    (fun t => count b t (j t)) u (fun t => 1 / (2 * window b t (j t) : ℝ)) x
    1 a zero_lt_one haPos hD bounds budget

end Q484.Height
