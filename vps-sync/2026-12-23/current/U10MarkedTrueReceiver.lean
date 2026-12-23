import U10SameLevelTrueTensor
import Q484.Mixed.ParameterClosure
import Q484.Local.PlaceIndex
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical NumberField
namespace Q484.OneEquation
open Q484.Geometry Q484.Readout Q484.TangentBase Q484.Spread Q484.Division Q484.Main
open Matrix Q484.U3Common Q484.Scales Q484.MovingCompare
open NumberField IsDedekindDomain Q484.CompareFull Q484.Criterion
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

section
open Q484.Signed MvPolynomial
variable {K F : Type} [Field K] [NumberField K] [NontriviallyNormedField F]
    [CharZero F] [Algebra K F] [IsScalarTower ℚ K F] [CompleteSpace F]
    [IsAlgClosed F] [IsUltrametricDist F]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (L : Type) [Field L] [NumberField L] [Algebra K L]
    (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    {Vars : Type} (Γp : Vars → F)
    (mem : ∀ i, Γp i ∈ closure (Set.range (IsScalarTower.toAlgHom ℚ K F)))
    (k : ℕ) {d : ℕ} (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars K))
    (e : Fin d → K) (f : MvPolynomial Vars K) (a : Vars → K)
open Q484.Local

def u10MarkedLogBase {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (c : E.parameters (Fin n)) (log : E.points →+ (Fin n → F))
    (hn : E.normalizedLog p c log) (x : E.points) :
    Fin n ⊕ Empty → ↥(cmBaseClosure p (IsScalarTower.toAlgHom ℚ K F)) :=
  Sum.elim (fun i => ⟨log x i, Q484.Mixed.normalizedLog_mem_closure E p c log hn x i⟩) 0

theorem u10MarkedTrueReceiver (truth : U10TrueTensorAt p L v₀ Γp mem k matrix e f a)
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (c : E.parameters (Fin n)) (log : E.points →+ (Fin n → F))
    (hn : E.normalizedLog p c log) (x : E.points) (s : ℕ) :
  let Kv := receiveField L p v₀
  let embed := fun v => algebraMap L (Kv v)
  ∃ ρ : ∀ v, ↥(cmBaseClosure p (IsScalarTower.toAlgHom ℚ K F)) →+* Kv v,
    (∀ v, Isometry (ρ v)) ∧
    (∀ v z, ρ v (groundMap p (IsScalarTower.toAlgHom ℚ K F) z) =
      embed v (algebraMap K L z)) ∧
    let point := fun v i => ρ v ⟨Γp i,mem i⟩
    ∃ (τ : ↥(primesOverFinset v₀ (𝓞 L)) → L →ₐ[K] F) (lift : ∀ v, Kv v →+* F),
      (∀ v, Isometry (lift v)) ∧
      (∀ v z, lift v (embed v z) = τ v z) ∧
      (∀ v, lift v ∘ point v = Γp) ∧
      (∀ v z, lift v (ρ v z) = z.val) ∧
      (∀ v y, ‖lift v y‖ = ‖y‖) ∧
      (∀ v i, ‖point v i‖ = ‖Γp i‖) ∧
      (∀ v (P : MvPolynomial Vars L), lift v (eval (point v) (MvPolynomial.map (embed v) P)) =
        eval₂Hom (τ v).toRingHom Γp P) ∧
      (∀ v (P : MvPolynomial Vars L), ‖eval (point v) (MvPolynomial.map (embed v) P)‖ =
        ‖eval₂Hom (τ v).toRingHom Γp P‖) ∧
      (∀ v (P : MvPolynomial Vars K), lift v (eval (point v)
        (MvPolynomial.map (embed v) (MvPolynomial.map (algebraMap K L) P))) =
          eval₂Hom (algebraMap K F) Γp P) ∧
      (∀ v j, eval (point v) (MvPolynomial.map (embed v) (MvPolynomial.map (algebraMap K L)
        (Q484.General.polynomialH k matrix e f a j))) =
          embed v (algebraMap K L (pureCoordinates k e j))) ∧
      let places := receivingPlaces L v₀
      let idx := (receivingIndex L v₀).symm
      let B := fun t : ↥places => Kv (idx t)
      let φ := fun t : ↥places => lift (idx t)
      let marked := fun (t : ↥places) (j : Fin n ⊕ Empty) =>
        ρ (idx t) (u10MarkedLogBase p E c log hn (s • x) j)
      let original := fun (t : ↥places) (j : Fin n ⊕ Empty) =>
        ρ (idx t) (u10MarkedLogBase p E c log hn x j)
      (∀ t (y : B t), ‖φ t y‖ = ‖y‖) ∧
      (∀ t j, φ t (marked t j) = Sum.elim (log (s • x)) (0 : Empty → F) j) ∧
      (∀ t z, φ t (embed (idx t) (algebraMap K L z)) = algebraMap K F z) ∧
      (∀ t j, φ t (original t j) = Sum.elim (log x) (0 : Empty → F) j) ∧
      (∀ t j, marked t j = s • original t j) ∧
      (∀ t i, φ t (point (idx t) i) = Γp i) ∧
      (∀ t z, φ t (embed (idx t) z) = τ (idx t) z) := by
  intro Kv embed
  obtain ⟨ρ,iso,base,τ,lift,hi,hl,htrue,hback,normLift,normPoint,ev,evNorm,evK,pure⟩ := truth
  refine ⟨ρ,iso,base,?_⟩
  intro point
  refine ⟨τ,lift,hi,hl,htrue,hback,normLift,normPoint,ev,evNorm,evK,pure,?_⟩
  intro places idx B φ marked original
  have image (y : E.points) (t : ↥places) (j : Fin n ⊕ Empty) :
      φ t (ρ (idx t) (u10MarkedLogBase p E c log hn y j)) =
        Sum.elim (log y) (0 : Empty → F) j := by
    refine (hback (idx t) (u10MarkedLogBase p E c log hn y j)).trans ?_
    cases j with
    | inl i => rfl
    | inr i => exact Empty.elim i
  refine ⟨fun t => normLift (idx t),image (s • x),?_,image x,?_,
    fun t i => congrFun (htrue (idx t)) i,fun t => hl (idx t)⟩
  · intro t z
    exact (hl (idx t) (algebraMap K L z)).trans ((τ (idx t)).commutes z)
  · intro t j
    apply (φ t).injective
    rw [map_nsmul]
    change φ t (ρ (idx t) (u10MarkedLogBase p E c log hn (s • x) j)) =
      s • φ t (ρ (idx t) (u10MarkedLogBase p E c log hn x j))
    rw [image (s • x) t j,image x t j,map_nsmul]
    cases j with
    | inl i => rfl
    | inr i => exact Empty.elim i

#print axioms u10MarkedTrueReceiver
end
end
end Q484.OneEquation
