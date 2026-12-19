import Q484.OneEquation.PresentedObstruction
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.OneEquation
open Q484.ChartPhysical Q484.Division Q484.Local
open Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true

open Q484.ReceivingFull Q484.Main Q484.Mixed
open Q484.CompareFull Q484.QuantTheta
open Q484.Tubes Q484.FourierCut
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

open Q484.MovingCompare Q484.Stopping NumberField IsDedekindDomain
open scoped NumberField
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

open Q484.General
open scoped Fin.CommRing
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 20000000

open Q484.Signed Q484.Criterion Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Corners Q484.Compression

open Q484.AddChange
theorem marked_arithmetic_lifts {K Ω L : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [IsScalarTower ℚ K L] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} (E : VectorExtension A)
    [IsAlgClosed L] [CompleteSpace L] [IsUltrametricDist L]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    {n : ℕ} {T : Type} [Fintype T]
    (R : E.points × Additive (T → Kˣ))
    (ep : (Fin n → L) → E.ambientPoints L) (v : Fin n → L) (w : T → L)
    {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} (good : chartGood params)
    (C : RegularChart E.total base ρ) (H δ : ℝ) (Cbad : ℕ)
    (mem : ∀ i, Sum.elim v w i ∈ closure (Set.range (IsScalarTower.toAlgHom ℚ K L)))
    (recv : MarkedReceivers (Ω := Ω) E p R ep v w good C H δ Cbad mem) :
    let place := markedPlace (IsScalarTower.toAlgHom ℚ K L).toRingHom
    ∀ {N : ℕ} [NeZero N] (_ : ¬ p ∣ N)
    (F : IntermediateField K Ω)
    (expE : (Fin n → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (Q : vectorPoints E T F) (hQ : N • Q = vectorMarked E T R)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hl : ∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T F Ω (label w)) = periodValue (complexProductExp expE) N w)
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    {dim l : ℕ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (hD : SectionDirectionsL (E := E) C params good D)
    (e : Fin dim ≃ Fin n ⊕ T)
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))

      [NumberField F] [FiniteDimensional K F]
      [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
      (incl : ∀ t, ↥(cmBaseClosure p (IsScalarTower.toAlgHom ℚ K L)) →+* receiveField F p place t)
      (iso : ∀ t, Isometry (incl t))
      (baseEq : ∀ t a, incl t (groundMap p (IsScalarTower.toAlgHom ℚ K L) a) =
        algebraMap F (receiveField F p place t) (algebraMap K F a)),
    let places := receivingPlaces F place
    let Kv := fun z : ↥places => receiveField F p place ((receivingIndex F place).symm z)
    let embed := fun z : ↥places => algebraMap F (Kv z)
    let point := fun z j => incl ((receivingIndex F place).symm z) ⟨Sum.elim v w j,mem j⟩
    ∃ (τ : F →ₐ[K] ℂ) (φ : ∀ z, Kv z →+* L),
      (∀ t x, ‖φ t x‖ = ‖x‖) ∧
      (∀ t j, φ t (point t j) = Sum.elim v w j) ∧
      (∀ t a, φ t (embed t (algebraMap K F a)) = algebraMap K L a) ∧
      (∀ x : F, τ x = algebraMap Ω ℂ (x : Ω)) := by
  intro place N nz hN F expE onto ker Q hQ label hl hi ho dim l D hD e ιe nf fin hm hover
    incl iso baseEq places Kv embed point
  let τ : F →ₐ[K] ℂ := (IsScalarTower.toAlgHom K Ω ℂ).comp F.val
  obtain ⟨σ,lift,isom,agree,pts,_⟩ :=
    recv hN F expE onto ker Q hQ label hl hi ho hD τ e ιe incl iso baseEq
  refine ⟨τ, fun t => lift ((receivingIndex F place).symm t), ?_, ?_, ?_, fun _ => rfl⟩
  · intro t x
    exact (isom _).norm_map_of_map_zero (map_zero _) x
  · intro t j
    exact congrFun (pts ((receivingIndex F place).symm t)) j
  · intro t a
    exact (agree _ _).trans ((σ _).commutes a)

#print axioms marked_arithmetic_lifts
end Q484.OneEquation
