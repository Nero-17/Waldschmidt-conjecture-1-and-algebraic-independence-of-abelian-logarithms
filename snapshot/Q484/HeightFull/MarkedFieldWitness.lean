import Q484.HeightFull.MarkedModelsMultiple
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Q484.Height
open NumberField hiding rootDiscr
open Q484.Geometry Q484.Readout Q484.Division Q484.Upper IntermediateField
variable {K Ω I : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  [IsAlgClosed Ω] [LinearOrder I] [Fintype I]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

set_option maxHeartbeats 3000000 in
theorem marked_field_witness
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType B.hom]
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (PairIndex I → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω))
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (D : IntermediateField K Ω) [FiniteDimensional K D] (T : Finset ℕ)
    (models : ∀ᶠ N in atTop, HasModelsOutside G B N R i p T) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 0 < k → ∀ n : ℤ,
      let N := m^k
      Function.Surjective (fun a : fieldRows B Ω => N • a) →
      ∀ _ : killedBy N (fieldRows B Ω) ≃+ ZMod N × ZMod N,
      ∃ (F : IntermediateField K Ω) (_ : FiniteDimensional K F) (_ : Normal K F),
        D ≤ F ∧ IsColumnComposite G B N (n • R) D F ∧
        (letI : NumberField F := towerNumberField K F
         (Module.finrank ℚ F : ℝ) + rootDiscr F ≤ (m:ℝ) ^ (k * (labelExponent I + 2) + 1)) ∧
        ∃ Q : schemePoints G (Over.mk (fieldSpecMap K F)),
          N • Q = restrictPoints G (fieldPointArrow K F) (n • R) ∧
          Function.Surjective (torsionProjection N (towerPoints K F Ω G)) ∧
          Function.Surjective (torsionProjection N (towerPoints K F Ω B)) := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 models
  filter_upwards [eventually_ge_atTop b, eventually_gt_atTop 0,
    marked_hfield_all_points G B i p hi hex D T] with m hm hpos bound
  intro k hk n N div β
  letI : NeZero N := ⟨pow_ne_zero _ hpos.ne'⟩
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨F,fin,norm,sub,degree,shape,point⟩ :=
    bounded_column_field G B N (n • R) i p hi hp hex div (AddEquiv.refl _) β D
  have H := marked_models_multiple G B N R i p T (hb N (hm.trans (Nat.le_self_pow hk.ne' m))) n
  exact ⟨F,fin,norm,sub,shape,bound k hk _ H F shape degree,point⟩

#print axioms marked_field_witness
end Q484.Height
