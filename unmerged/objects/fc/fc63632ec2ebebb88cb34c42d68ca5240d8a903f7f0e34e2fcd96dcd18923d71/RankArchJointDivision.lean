import Q484.HeightComplex.RankArchJointZ
import Q484.HeightFull.MarkedFieldWitness
import Q484.HeightFull.MarkedUnitOrbitNatural
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Q484.Height
open NumberField hiding rootDiscr
open Q484.Geometry Q484.Readout Q484.Division Q484.Upper IntermediateField Q484.HeightFull
set_option maxHeartbeats 1800000
variable {K Ω I : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  [IsAlgClosed Ω] [LinearOrder I] [Fintype I]
  {G G₀ : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj G₀] [IsCommMonObj G₀]
  (B : Over (Spec (.of K))) [GrpObj B] [IsCommMonObj B]

theorem rankArchJointDivisionCore
    [LocallyOfFiniteType G₀.hom] [LocallyOfFiniteType B.hom]
    (r₀ : G ⟶ G₀) [IsMonHom r₀]
    (Rstar : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (PairIndex I → Additive Ωˣ) →+ fieldRows G₀ Ω)
    (p : fieldRows G₀ Ω →+ (I → fieldRows B Ω))
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (D : IntermediateField K Ω) [FiniteDimensional K D] (T : Finset ℕ)
    (models : ∀ᶠ N in atTop, HasModelsOutside G₀ B N (markedGroundMap r₀ Rstar) i p T)
    (lift : ∀ (F : IntermediateField K Ω) (N : ℕ), 0 < N →
      ∀ (x : fieldRows G F) (y : fieldRows G₀ F), N • y = mapFieldPoints r₀ x →
        ∃! z, N • z = x ∧ mapFieldPoints r₀ z = y) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 0 < k →
      let N := m^k
      Function.Surjective (fun a : fieldRows B Ω => N • a) →
      ∀ _ : killedBy N (fieldRows B Ω) ≃+ ZMod N × ZMod N,
      ∃ (F : IntermediateField K Ω) (_ : FiniteDimensional K F) (_ : Normal K F),
        D ≤ F ∧ IsColumnComposite G₀ B N (markedGroundMap r₀ Rstar) D F ∧
        (letI : NumberField F := towerNumberField K F
         (Module.finrank ℚ F : ℝ) + rootDiscr F ≤ (m:ℝ) ^ (k * (labelExponent I + 2) + 1)) ∧
        Function.Surjective (torsionProjection N (towerPoints K F Ω G₀)) ∧
        ∃ Q : fieldRows G F, N • Q = restrictPoints G (fieldPointArrow K F) Rstar ∧
          Nonempty (killedBy N (fieldRows B F) ≃+ ZMod N × ZMod N) := by
  filter_upwards [marked_field_witness G₀ B (markedGroundMap r₀ Rstar) i p hi hp hex D T models,
    eventually_gt_atTop 0] with m h hm
  intro k hk N div β
  have hw := h k hk 1 div β
  simp only [one_smul] at hw
  obtain ⟨F,fin,norm,sub,shape,cost,y,hy,hG,hB⟩ := hw
  rw [markedOrbitNatural] at hy
  obtain ⟨Q,hQ,_⟩ := lift F N (pow_pos hm k) _ y hy
  have inj : Function.Injective (torsionProjection N (towerPoints K F Ω B)) :=
    fun _ _ e => Subtype.ext (towerPoints_injective K F Ω B (congrArg Subtype.val e))
  exact ⟨F,fin,norm,sub,shape,cost,hG,Q,hQ.1,⟨(AddEquiv.ofBijective _ ⟨inj,hB⟩).trans β⟩⟩
variable {A : AbelianVariety K} (E : VectorExtension A)
    (u₀ : G₀ ⟶ (∏ᶜ fun _ : I => A.variety))
    [∀ j, IsMonHom (u₀ ≫ Pi.π (fun _ : I => A.variety) j)]
    (r₀ : G ⟶ G₀) (vE : G ⟶ ∏ᶜ fun _ : I => E.total)
    (joint : IsPullback r₀ vE u₀ (Pi.lift fun i => Pi.π (fun _ : I => E.total) i ≫ E.projection))
    [IsMonHom r₀] [∀ j, IsMonHom (vE ≫ Pi.π (fun _ : I => E.total) j)]

include joint in
theorem rankArchJointDivision
    [LocallyOfFiniteType G₀.hom] [LocallyOfFiniteType B.hom]
    (Rstar : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (PairIndex I → Additive Ωˣ) →+ fieldRows G₀ Ω)
    (p : fieldRows G₀ Ω →+ (I → fieldRows B Ω))
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (D : IntermediateField K Ω) [FiniteDimensional K D] (T : Finset ℕ)
    (models : ∀ᶠ N in atTop, HasModelsOutside G₀ B N (markedGroundMap r₀ Rstar) i p T)
    :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 0 < k →
      let N := m^k
      Function.Surjective (fun a : fieldRows B Ω => N • a) →
      ∀ _ : killedBy N (fieldRows B Ω) ≃+ ZMod N × ZMod N,
      ∃ (F : IntermediateField K Ω) (_ : FiniteDimensional K F) (_ : Normal K F),
        D ≤ F ∧ IsColumnComposite G₀ B N (markedGroundMap r₀ Rstar) D F ∧
        (letI : NumberField F := towerNumberField K F
         (Module.finrank ℚ F : ℝ) + rootDiscr F ≤ (m:ℝ) ^ (k * (labelExponent I + 2) + 1)) ∧
        Function.Surjective (torsionProjection N (towerPoints K F Ω G₀)) ∧
        ∃ Q : fieldRows G F, N • Q = restrictPoints G (fieldPointArrow K F) Rstar ∧
          Nonempty (killedBy N (fieldRows B F) ≃+ ZMod N × ZMod N) := by
  refine rankArchJointDivisionCore B r₀ Rstar i p hi hp hex D T models ?_
  intro F N hN x y hy
  letI : NeZero N := ⟨hN.ne'⟩
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  exact rankArchJointZ E u₀ r₀ vE joint x y hy
#print axioms rankArchJointDivision
end Q484.Height
