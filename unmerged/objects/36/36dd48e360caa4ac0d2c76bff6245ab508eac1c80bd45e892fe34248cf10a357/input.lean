import Q484.Main.RegisterStability
import Q484.Main.RegisterEvent
import Q484.PositiveSection.RegisterPhysicalData
import Q484.MovingCompare.OrbitRegisterField
import Q484.MovingCompare.OrbitRegister
import Q484.MovingCompare.OrbitProbability
import Q484.MovingCompare.FullScale
import Q484.Main.MarkedTowerBound
import Q484.Main.RegisterBoxStage
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical TensorProduct NumberField Fin.CommRing
open MvPolynomial Matrix Module Asymptotics Q484.Criterion
namespace Q484.Main
open Q484.Arch Q484.TangentBase Q484.Spread Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Q484.Upper

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}
    {n : ℕ} [Nonempty (Fin n)]
    {M : Type} [NontriviallyNormedField M] [CharZero M] [Algebra K M]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]

set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open Topology Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange
attribute [local instance] sectionAlgebra

open Q484.PositiveSection Q484.Local Q484.Division
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
def registeredTower (E : VectorExtension A) (R : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (basis : Module.Basis (Fin n) ℤ exp.ker)
    (f : MvPolynomial (Fin n) ℚ) (p : ℕ)
    (eₚ : (Fin n → M) → E.ambientPoints M) (vₚ : Fin n → M)
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J] (C : RegularChart E.total base J) (H : ℝ) : Prop :=
    let V := lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)
    let t := baseCoordinates ℂ params good
    let τ := (2 : ℂ) * Real.pi * Complex.I
    let power := max 2 f.totalDegree
    let k := Fintype.card (Fin n) * power
    let d := Fintype.card (Fin k → Letter (Fin n))
    let b := 100 * d * k
    ∃ (i : K) (S : Finset ℕ) (e : ((Fin n) → ℂ) ≃ₗ[ℂ] V) (u : V)
      (a : (Fin n) → ℤ) (c : (Fin k → Letter (Fin n)) → ℚ) (j q : ℕ → ℕ),
      let U := scaledPeriod e t τ
      let v := t u
      i^2 = -1 ∧ algebraMap K ℂ i = Complex.I ∧ (∀ l ∈ S, Nat.Prime l) ∧
      2 ≤ k ∧ 0 < b ∧ τ ≠ 0 ∧
      (∀ z : (Fin n) → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ n : ℤ, z i = n) ∧
      exp u = towerPoints K Ω ℂ E.total (restrictPoints E.total (fieldPointArrow K Ω) R) ∧
      IsUnit U.det ∧ (∀ i, e (Pi.single i 1) = (basis i : V)) ∧
      periodComparison (periodMatrix e t) v (τ, -(U *ᵥ v), U) =
        (τ, 0, τ • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
      aeval (fun i => (a i : ℂ)) f ≠ 0 ∧
      (∀ x, continuousRationalFunctional ℂ c (sample k τ U x) = U.det ^ power * aeval x f) ∧
      Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => degree b r (j r)) atTop atTop ∧
      (∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r)) ∧
    let emb := towerPoints K Ω ℂ E.total
    let F := fun r => stageSystem k τ U v d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let m := fun r => sampledIndex (F r) (P r) (q r)
    let N := fun r => m r ^ k
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∃ (L : ℕ → IntermediateField K Ω)
      (_fin : ∀ r, FiniteDimensional K (L r)) (_norm : ∀ r, Normal K (L r))
      (_enum : ∀ r, Fintype (L r ≃ₐ[K] L r)),
      letI : ∀ r, FiniteDimensional K (L r) := _fin
      letI : ∀ r, Normal K (L r) := _norm
      letI : ∀ r, Fintype (L r ≃ₐ[K] L r) := _enum
      (∀ r, towerEmbedding (L r) (algebraMap K (L r) i) = Complex.I) ∧
      (∀ᶠ r in atTop, ∀ z : Ω, z ^ N r = 1 → z ∈ L r) ∧
      (∀ᶠ r in atTop, Module.finrank K (L r) ≤
        N r ^ (Fintype.card (Fin n) ^ 2 + Fintype.card (Fin n) + 1)) ∧
      (∀ᶠ r in atTop, ∃ Q : fieldRows E.total Ω,
        N r • Q = restrictPoints E.total (fieldPointArrow K Ω) R ∧
        L r = Q484.Division.levelField (N r) Q ∧
        (L r).fixingSubgroup = Q484.Division.divStabilizer K Ω (N r) Q) ∧
      (∀ᶠ r in atTop, letI : NumberField (L r) := towerNumberField K (L r)
        Q484.Division.unramifiedOutside K (L r) (S ∪ (N r).primeFactors) ∧
        (Module.finrank ℚ (L r) : ℝ) + Q484.Division.rootDiscr (L r) ≤
          Q484.Division.divisionBoundConstant K S * (m r : ℝ) ^
            (k * (Fintype.card (Fin n) ^ 2 + Fintype.card (Fin n) + 1 + 1))) ∧
      ∃ (Q : ∀ r, fieldRows E.total (L r))
        (label : ∀ r, ((Fin n) → ZMod (N r)) →+ fieldRows E.total (L r))
        (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord (Fin n) k → ZMod l.val))
        (hB : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)),
      (∀ᶠ r in atTop, emb (towerPoints K (L r) Ω E.total (Q r)) = exp ((N r : ℂ)⁻¹ • u)) ∧
      (∀ᶠ r in atTop, ∀ y, emb (towerPoints K (L r) Ω E.total (label r y)) =
        periodValue (exp.comp e.toLinearMap.toAddMonoidHom) (N r) y) ∧
      (∀ᶠ r in atTop,
        N r • towerPoints K (L r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) R ∧
        Function.Injective (label r) ∧
        ∀ t : fieldRows E.total (L r), N r • t = 0 → ∃ y, label r y = t) ∧
      receivingRows E eₚ vₚ C.U C.coord H k m L Q label ∧
      PaperScale m (fun r => degree b r (j r)) ∧
      towerSamplingBound (k := k) (m := m) (D := L) (Q := Q) (label := label)
        E eₚ vₚ C H R params good e exp u (fun r => degree b r (j r)) ∧
      registerBoxData (k := k) (m := m) (D := L) (Q := Q) (label := label)
        E R params good e u (fun r => degree b r (j r)) (1/(b:ℝ)) ∧
        (∀ᶠ r in atTop, ∀ z ∈ equationSpace ℂ (F r), ∀ x : (Fin n) → ℂ,
          tensorShear k x z ∈ equationSpace ℂ (F r)) ∧
        ∀ D : ℕ,
    PaperScale m (fun r => degree b r (j r)) ∧
    ((fun r => Real.log ((2:ℝ)^Scales.count b r (j r))) =o[atTop]
      (fun r => Real.log (degree b r (j r) : ℝ))) ∧
    ∀ᶠ r in atTop,
      let V := equationSpace ℚ (F r) ⊓ LinearMap.ker (rationalFunctional ℚ c)
      let N := m r ^ k
      0 < finrank ℚ V ∧ finrank ℚ V + 1 = finrank ℤ (integralSolutions (F r)) ∧
      HasJetBasis τ U f a V (Scales.count b r (j r)) (m r) D ∧
      0 < N ∧ ¬p ∣ m r ∧
      ∀ [NeZero N], ∃ S : AddSubgroup (TensorWord (Fin n) k → ZMod N),
        S.index = m r ∧
        (∀ [Fintype S], sampledBounds (sample k τ U v) (m r) k N S) ∧
        ∀ g : CoordinateAut (TensorWord (Fin n) k) N,
          FrequencyBudget (S.map g.toAddEquiv.toAddMonoidHom)
            ((rationalLattice V).toAddSubgroup.map (reduceIntegral N)) (degree b r (j r))

end Q484.Main

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical Fin.CommRing
namespace Q484.Main
open Q484.Upper Q484.MovingCompare Q484.Scales Q484.Quant Q484.Readout Q484.Geometry
open Q484.PositiveSection Q484.TangentBase Q484.Stopping Q484.Arch Q484.Smooth
open Q484.Spread Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ} [Nonempty (Fin n)]

variable (register_probability : ∀ (E : VectorExtension A) (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (im : K) (him : algebraMap K ℂ im = Complex.I)
    {k p b : ℕ} {j q : ℕ → ℕ}
    (hk : 2 ≤ k)
    (hb : 100*(Fintype.card (Fin 1 × Letter (Fin n)))^k*k ≤ b)
    (hs : ∀ᶠ r in atTop, SelectedAt k (2 * Real.pi * Complex.I)
      (scaledPeriod period (baseCoordinates ℂ params good) (2 * Real.pi * Complex.I))
      (baseCoordinates ℂ params good mark) p b
      ((Fintype.card (Fin 1 × Letter (Fin n)))^k) r (j r) (q r))
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    (fw : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)
    (L : ℕ → IntermediateField K Ω)
    [∀ r, Normal K (L r)] [∀ r, FiniteDimensional K (L r)]
    [∀ r, Fintype (L r ≃ₐ[K] L r)] (Q : ∀ r, fieldRows E.total (L r))
    (Z : ℝ) (z : ℕ),
    let t := baseCoordinates ℂ params good
    let d := (Fintype.card (Fin 1 × Letter (Fin n)))^k
    let τ := 2 * Real.pi * Complex.I
    let F := fun r => stageSystem k τ (scaledPeriod period t τ) (t mark) d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let m := fun r => sampledIndex (F r) (P r) (q r)
    let N := fun r => m r ^ k
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∀ (label : ∀ r, (Fin n → ZMod (N r)) →+ fieldRows E.total (L r))
      (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord (Fin n) k → ZMod l.val))
      (hB : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)),
      (∀ᶠ r in atTop, letI : NumberField (L r) := towerNumberField K (L r)
        (Module.finrank ℚ (L r) : ℝ) + Q484.Division.rootDiscr (L r) ≤ Z*(m r:ℝ)^z) →
      registerPhysicalData (k := k) (m := m) (D := L) (Q := Q) (label := label)
        E R₀ params good period mark (fun r => degree b r (j r)) (1/(b:ℝ)) →
      ∀ᶠ r in atTop, ∀ [NeZero (N r)] (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (hi : Function.Injective (label r))
        (ho : ∀ y : fieldRows E.total (L r), N r • y = 0 → ∃ u, label r u = y)
        (hf : ∀ g : L r ≃ₐ[K] L r, g • (N r • Q r) = N r • Q r)
        (v : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ((univ.filter (fun g : L r ≃ₐ[K] L r =>
          complementEvent (W r) (B r) (hB r)
            (fun l => galOrdered (hdv l) (label r) hi ho (Q r) hf k)
            (Q484.Scales.count b r (j r)) g v)).card : ℝ) /
          (univ : Finset (L r ≃ₐ[K] L r)).card ≤
          (Module.finrank ℚ K : ℝ) * (degree b r (j r) : ℝ)^(-(1/(b:ℝ))))
include register_probability
/-- The same marked tower controls every choice of the complementary graphs. -/
theorem register_selected (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (im : K) (him : algebraMap K ℂ im = Complex.I)
    {k p b d : ℕ} {j q : ℕ → ℕ}
    (hk : 2 ≤ k) (hd : d = Fintype.card (Fin k → Letter (Fin n)))
    (hb : 100*d*k ≤ b)
    (hs : ∀ᶠ r in atTop, SelectedAt k (2 * Real.pi * Complex.I)
      (scaledPeriod period (baseCoordinates ℂ params good) (2 * Real.pi * Complex.I))
      (baseCoordinates ℂ params good mark) p b
      d r (j r) (q r))
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    (fw : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)
    (L : ℕ → IntermediateField K Ω)
    [∀ r, Normal K (L r)] [∀ r, FiniteDimensional K (L r)]
    [∀ r, Fintype (L r ≃ₐ[K] L r)] (Q : ∀ r, fieldRows E.total (L r))
    (Z : ℝ) (z : ℕ) :
    let t := baseCoordinates ℂ params good
    let τ := 2 * Real.pi * Complex.I
    let F := fun r => stageSystem k τ (scaledPeriod period t τ) (t mark) d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let m := fun r => sampledIndex (F r) (P r) (q r)
    let N := fun r => m r ^ k
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∀ (label : ∀ r, (Fin n → ZMod (N r)) →+ fieldRows E.total (L r))
      (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord (Fin n) k → ZMod l.val))
      (hB : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)),
      (∀ᶠ r in atTop, letI : NumberField (L r) := towerNumberField K (L r)
        (Module.finrank ℚ (L r) : ℝ) + Q484.Division.rootDiscr (L r) ≤ Z*(m r:ℝ)^z) →
      registerPhysicalData (k := k) (m := m) (D := L) (Q := Q) (label := label)
        E R₀ params good period mark (fun r => degree b r (j r)) (1/(b:ℝ)) →
      ∀ᶠ r in atTop, ∀ [NeZero (N r)] (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (hi : Function.Injective (label r))
        (ho : ∀ y : fieldRows E.total (L r), N r • y = 0 → ∃ u, label r u = y)
        (hf : ∀ g : L r ≃ₐ[K] L r, g • (N r • Q r) = N r • Q r)
        (v : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ((univ.filter (fun g : L r ≃ₐ[K] L r =>
          complementEvent (W r) (B r) (hB r)
            (fun l => galOrdered (hdv l) (label r) hi ho (Q r) hf k)
            (Q484.Scales.count b r (j r)) g v)).card : ℝ) /
          (univ : Finset (L r ≃ₐ[K] L r)).card ≤
          (Module.finrank ℚ K : ℝ) * (degree b r (j r) : ℝ)^(-(1/(b:ℝ))) := by
  have heq : d = (Fintype.card (Fin 1 × Letter (Fin n)))^k := hd.trans (by simp [Fintype.card_fun])
  clear hd
  subst d
  exact register_probability E R₀ params good period mark im him hk hb hs planes fw L Q Z z

end Q484.Main

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical TensorProduct NumberField Fin.CommRing
open MvPolynomial Matrix Module Asymptotics Q484.Criterion
namespace Q484.Main
open Q484.Arch Q484.TangentBase Q484.Spread Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Q484.Upper

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}
    {n : ℕ} [Nonempty (Fin n)]
    {M : Type} [NontriviallyNormedField M] [CharZero M] [Algebra K M]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]

set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open Topology Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange
attribute [local instance] sectionAlgebra

open Q484.PositiveSection Q484.Local Q484.Division
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

open Q484.MovingCompare Q484.Smooth Q484.FourierCut Q484.Tubes
open IsDedekindDomain
open Q484.Quant Finset
variable (register_probability : ∀ (E : VectorExtension A) (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (im : K) (him : algebraMap K ℂ im = Complex.I)
    {k p b : ℕ} {j q : ℕ → ℕ}
    (hk : 2 ≤ k)
    (hb : 100*(Fintype.card (Fin 1 × Letter (Fin n)))^k*k ≤ b)
    (hs : ∀ᶠ r in atTop, SelectedAt k (2 * Real.pi * Complex.I)
      (scaledPeriod period (baseCoordinates ℂ params good) (2 * Real.pi * Complex.I))
      (baseCoordinates ℂ params good mark) p b
      ((Fintype.card (Fin 1 × Letter (Fin n)))^k) r (j r) (q r))
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    (fw : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)
    (L : ℕ → IntermediateField K Ω)
    [∀ r, Normal K (L r)] [∀ r, FiniteDimensional K (L r)]
    [∀ r, Fintype (L r ≃ₐ[K] L r)] (Q : ∀ r, fieldRows E.total (L r))
    (Z : ℝ) (z : ℕ),
    let t := baseCoordinates ℂ params good
    let d := (Fintype.card (Fin 1 × Letter (Fin n)))^k
    let τ := 2 * Real.pi * Complex.I
    let F := fun r => stageSystem k τ (scaledPeriod period t τ) (t mark) d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let m := fun r => sampledIndex (F r) (P r) (q r)
    let N := fun r => m r ^ k
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∀ (label : ∀ r, (Fin n → ZMod (N r)) →+ fieldRows E.total (L r))
      (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord (Fin n) k → ZMod l.val))
      (hB : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l)),
      (∀ᶠ r in atTop, letI : NumberField (L r) := towerNumberField K (L r)
        (Module.finrank ℚ (L r) : ℝ) + Q484.Division.rootDiscr (L r) ≤ Z*(m r:ℝ)^z) →
      registerPhysicalData (k := k) (m := m) (D := L) (Q := Q) (label := label)
        E R₀ params good period mark (fun r => degree b r (j r)) (1/(b:ℝ)) →
      ∀ᶠ r in atTop, ∀ [NeZero (N r)] (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (hi : Function.Injective (label r))
        (ho : ∀ y : fieldRows E.total (L r), N r • y = 0 → ∃ u, label r u = y)
        (hf : ∀ g : L r ≃ₐ[K] L r, g • (N r • Q r) = N r • Q r)
        (v : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ((univ.filter (fun g : L r ≃ₐ[K] L r =>
          complementEvent (W r) (B r) (hB r)
            (fun l => galOrdered (hdv l) (label r) hi ho (Q r) hf k)
            (Q484.Scales.count b r (j r)) g v)).card : ℝ) /
          (univ : Finset (L r ≃ₐ[K] L r)).card ≤
          (Module.finrank ℚ K : ℝ) * (degree b r (j r) : ℝ)^(-(1/(b:ℝ))))
include register_probability
variable (registerPhysicalStage : ∀ (E : VectorExtension A)
    {k : ℕ} {m : ℕ → ℕ} {D : ℕ → IntermediateField K Ω}
    {Q : ∀ r, fieldRows E.total (D r)}
    {label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r)}
    (R₀ : E.points)
    (params : E.parameters (Fin n)) (good : chartGood params)
    [fin : ∀ r, FiniteDimensional K (D r)]
    (period : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (aux : ℕ → ℕ) (α : ℝ)
    (hscale : PaperScale m aux) (hk : 2 ≤ k)
    (boxes : registerBoxData (k := k) (m := m) (D := D) (Q := Q) (label := label) E R₀ params good period mark aux α),
    registerPhysicalData (k := k) (m := m) (D := D) (Q := Q) (label := label) E R₀ params good period mark aux α)
include registerPhysicalStage
include ac nf in
theorem registered_tower [IsAlgClosed M] [IsUltrametricDist M]
    (E : VectorExtension A) (R : E.points)
    (hdense : DenseRange (fun r : ℤ =>
      pointSupport A.variety (r • E.project (fieldSource K) R).toMul))
    (cd : CD17 A (E.project (fieldSource K) R) Ω)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (basis : Module.Basis (Fin n) ℤ exp.ker)
    (f : MvPolynomial (Fin n) ℚ) (p : ℕ) [Fact p.Prime]
    (eₚ : (Fin n → M) → E.ambientPoints M) (vₚ : Fin n → M)
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J] (C : RegularChart E.total base J) (H : ℝ)
    (hn : ‖(p : M)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K M))
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    {Idx : Type} [Fintype Idx] (F : A.variety.left ⟶ space Idx K) (i₀ : Idx)
    [IsClosedImmersion F] (hf : F ≫ projection Idx K = A.variety.hom)
    (hi₀ : F ⁻¹ᵁ U K i₀ ≠ ⊥) (hne : Nonempty (F ⁻¹ᵁ U K i₀))
    (hC : C.U = E.projection.left ⁻¹ᵁ (F ⁻¹ᵁ U K i₀))
    (count : letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K; powerTorsionSource K Ω)
    (hggk : GGKComparison (K := K) A)
    (hpos : 0 < n) (hdim : n = 2 * Module.finrank K (lieSpace A.variety A.origin))
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    (fw : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (data : selectedTowerBound (Ω := Ω) E R params good exp basis f p eₚ vₚ C H) :
    registeredTower (Ω := Ω) E R params good exp basis f p eₚ vₚ C H := by
  letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  unfold registeredTower
  intro V t τ power k d b
  obtain ⟨i,S,e,u,a,c,j,q,hi,hiC,hS,hk,hb,hτ,ker,hu,hU,he,hcmp,ha,read,hN,hD,h,
    L,hfin,hnorm,enum,hiL,roots,size,hfield,grow,Q,label,B,hB,hQ,hl,hdata,rows,scales,sampling,_⟩ := data
  letI : ∀ r, FiniteDimensional K (L r) := hfin
  letI : ∀ r, Normal K (L r) := hnorm
  letI : ∀ r, Fintype (L r ≃ₐ[K] L r) := enum
  have prime := (selected_bounds h).mono fun r hr =>
    (mt ((Fact.out : p.Prime).dvd_of_dvd_pow (n := k)) hr.2)
  have disc := grow.mono fun r hr => hr.2
  let Z := Q484.Division.divisionBoundConstant K S
  let z := k * (Fintype.card (Fin n) ^ 2 + Fintype.card (Fin n) + 1 + 1)
  have boxes := register_box_stage E eₚ vₚ C H i hiC R params good e exp hexp onto u
    (fun r => degree b r (j r)) scales p hn place heq rows bost F i₀ hf hi₀ hne hC
    count hggk hpos hk hdim fw (by simpa only [Fintype.card_fin] using size) prime
    Z z disc (by positivity : 0 < 1/(b:ℝ)) roots sampling
  have phys := registerPhysicalStage E R params good e u (fun r => degree b r (j r)) (1/(b:ℝ))
    scales hk boxes
  have prob := register_selected E (register_probability := register_probability) R params good e u i hiC hk (d := d) rfl le_rfl h
    planes fw L Q Z z label B hB disc phys
  refine ⟨i,S,e,u,a,c,j,q,hi,hiC,hS,hk,hb,hτ,ker,hu,hU,he,hcmp,ha,read,hN,hD,h,
    L,hfin,hnorm,enum,hiL,roots,size,hfield,grow,Q,label,B,hB,hQ,hl,hdata,rows,scales,sampling,boxes,?_⟩
  exact register_four_tests E R hdense cd rfl h hb (fun r => ↥(L r)) Q label B hB hdata prob
    (lt_of_lt_of_le (by decide : 0 < 2) hk) hτ hU.ne_zero f a c _ (pow_ne_zero _ hU.ne_zero) ha read hN

end Q484.Main

