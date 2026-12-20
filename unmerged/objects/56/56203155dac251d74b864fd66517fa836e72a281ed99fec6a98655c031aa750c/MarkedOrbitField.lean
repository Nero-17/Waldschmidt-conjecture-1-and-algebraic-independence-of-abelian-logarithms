import Q484.HeightComplex.RankArchJointDivision
import Q484.HeightFull.MarkedOrbitRoot
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Q484.Height
open NumberField hiding rootDiscr
open Q484.Geometry Q484.Readout Q484.Division Q484.Upper IntermediateField Q484.HeightFull
attribute [-instance] IntermediateField.instSMulSubtypeMem
set_option maxHeartbeats 2000000
variable {K Ω I : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field Ω] [Algebra K Ω] [IsGalois K Ω] [IsAlgClosed Ω] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ] [LinearOrder I] [Fintype I] [Nonempty I]
    {G G₀ : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj G₀] [IsCommMonObj G₀]
variable {A : AbelianVariety K} (E : VectorExtension A)
    (u₀ : G₀ ⟶ (∏ᶜ fun _ : I => A.variety))
    [∀ j, IsMonHom (u₀ ≫ Pi.π (fun _ : I => A.variety) j)]
    (r₀ : G ⟶ G₀) (vE : G ⟶ ∏ᶜ fun _ : I => E.total)
    (joint : IsPullback r₀ vE u₀ (Pi.lift fun i => Pi.π (fun _ : I => E.total) i ≫ E.projection))
    [IsMonHom r₀] [∀ j, IsMonHom (vE ≫ Pi.π (fun _ : I => E.total) j)]


include joint in
theorem markedOrbitField
    [LocallyOfFiniteType G₀.hom] [LocallyOfFiniteType A.variety.hom]
    (Rstar : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (i : (PairIndex I → Additive Ωˣ) →+ fieldRows G₀ Ω)
    (p : fieldRows G₀ Ω →+ (I → fieldRows A.variety Ω))
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (D : IntermediateField K Ω) [FiniteDimensional K D] (T : Finset ℕ)
    (models : ∀ᶠ N in atTop, HasModelsOutside G₀ A.variety N (markedGroundMap r₀ Rstar) i p T)

    (gal : ∀ (σ : Ω ≃ₐ[K] Ω) (z : Ωˣ), σ • i (fun _ => Additive.ofMul z) =
      i (fun _ => Additive.ofMul (Units.map σ.toMonoidHom z))) (imag : K) (hiσ : algebraMap K ℂ imag = Complex.I) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 0 < k →
      let N := m^k
      ∀ [NeZero N], Function.Surjective (fun a : fieldRows A.variety Ω => N • a) →
      ∀ _ : killedBy N (fieldRows A.variety Ω) ≃+ ZMod N × ZMod N,
      ∃ (F : IntermediateField K Ω) (_ : FiniteDimensional K F) (_ : Normal K F),
        D ≤ F ∧ IsColumnComposite G₀ A.variety N (markedGroundMap r₀ Rstar) D F ∧
        (letI : NumberField F := towerNumberField K F
         (Module.finrank ℚ F : ℝ) + rootDiscr F ≤ (m:ℝ) ^ (k * (labelExponent I + 2) + 1)) ∧
        Function.Surjective (torsionProjection N (towerPoints K F Ω G₀)) ∧
        ∃ (σF : F →ₐ[ℚ] ℂ) (ζ : F),
        (letI : Algebra F ℂ := σF.toRingHom.toAlgebra
         IsScalarTower K F ℂ ∧ IsScalarTower F Ω ℂ) ∧ σF (algebraMap K F imag) = Complex.I ∧
        σF ζ = ZMod.stdAddChar (1 : ZMod N) ∧ ζ ^ N = 1 ∧
        ∃ Q : fieldRows G F, N • Q = restrictPoints G (fieldPointArrow K F) Rstar ∧
          Nonempty (killedBy N (fieldRows A.variety F) ≃+ ZMod N × ZMod N) := by
  filter_upwards [rankArchJointDivision A.variety E u₀ r₀ vE joint Rstar i p hi hp hex D T models,
    eventually_gt_atTop 1] with m chooseField hm
  intro k hk N _ div β
  obtain ⟨F,fin,norm,sub,shape,cost,split,more⟩ := chooseField k hk div β
  letI : Nonempty (PairIndex I) := ⟨⟨(Classical.arbitrary I,Classical.arbitrary I),le_rfl⟩⟩
  have hn : 1 < N := one_lt_pow₀ hm hk.ne'
  obtain ⟨σF,hs,hsΩ,ζ,hζ,hpow⟩ := markedOrbitRoot F N hn i hi gal split
  refine ⟨F,fin,norm,sub,shape,cost,split,σF,ζ,?_,(hs imag).trans hiσ,hζ,hpow,more⟩
  letI : Algebra F ℂ := σF.toRingHom.toAlgebra
  exact ⟨IsScalarTower.of_algebraMap_eq (fun x => (hs x).symm),hsΩ⟩

#print axioms markedOrbitField
end Q484.Height
