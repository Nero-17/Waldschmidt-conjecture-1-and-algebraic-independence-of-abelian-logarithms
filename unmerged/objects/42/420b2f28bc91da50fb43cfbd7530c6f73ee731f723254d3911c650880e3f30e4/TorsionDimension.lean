import Q484.Local.AffineProductDimension

namespace Q484.Local
open scoped TensorProduct
open Order

private theorem fwFiniteDimLE {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.Finite) : ringKrullDim S ≤ ringKrullDim R := by
  let : Algebra R S := f.toAlgebra
  let : Module.Finite R S := hf
  refine krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
  intro p q hp
  exact Ideal.IsIntegral.under_lt_under (R := R) (show p.asIdeal < q.asIdeal from hp)

private theorem fwFiniteDimEq {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.Finite) (hi : Function.Injective f) :
    ringKrullDim S = ringKrullDim R := by
  let : Algebra R S := f.toAlgebra
  let : Module.Finite R S := hf
  let g := PrimeSpectrum.comap (algebraMap R S)
  have hm : StrictMono g := by
    intro p q hp
    exact Ideal.IsIntegral.under_lt_under (R := R) (show p.asIdeal < q.asIdeal from hp)
  have hu (p : PrimeSpectrum S) (q : PrimeSpectrum R) (h : g p < q) :
      ∃ r, p < r ∧ g r = q := by
    obtain ⟨I,hle,hI,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q.asIdeal p.asIdeal h.le
    have e : g ⟨I,hI⟩ = q := PrimeSpectrum.ext he
    refine ⟨⟨I,hI⟩, lt_of_le_of_ne hle ?_, e⟩
    exact fun h' => h.ne ((congrArg g h').trans e)
  refine le_antisymm (fwFiniteDimLE f hf) ?_
  unfold ringKrullDim
  rw [krullDim_eq_iSup_coheight, krullDim_eq_iSup_coheight]
  refine iSup_le fun q => ?_
  obtain ⟨I,_,hI,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q.asIdeal (⊥ : Ideal S)
    (by change Ideal.comap (algebraMap R S) (⊥ : Ideal S) ≤ q.asIdeal
        rw [Ideal.comap_bot_of_injective _ (show Function.Injective (algebraMap R S) from hi)]; exact bot_le)
  have e : g ⟨I,hI⟩ = q := PrimeSpectrum.ext he
  refine le_trans ?_ (le_iSup _ (⟨I,hI⟩ : PrimeSpectrum S))
  rw [coheight_eq_of_strictMono g hm hu, e]

private theorem fwTensorDimension (K A B : Type) [Field K] [CommRing A] [CommRing B] [IsNoetherianRing A]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K B] :
    ringKrullDim (A ⊗[K] B) ≤ ringKrullDim A + ringKrullDim B := by
  cases subsingleton_or_nontrivial B with
  | inl h =>
    have he := congrArg (Algebra.TensorProduct.includeRight : B →ₐ[K] A ⊗[K] B)
      (Subsingleton.elim (0 : B) 1)
    rw [map_zero, map_one] at he
    let := subsingleton_of_zero_eq_one he
    rw [ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  | inr h =>
    obtain ⟨n,f,hi,hf⟩ := exists_finite_inj_algHom_of_fg K B
    have hB := fwFiniteDimEq f.toRingHom hf hi

    have hd := fwFiniteDimLE _ (RingHom.Finite.tensorProductMap
      (f := AlgHom.id K A) (RingEquiv.refl A).finite (g := f) hf)
    have e : A ⊗[K] MvPolynomial (Fin n) K ≃ₐ[A] MvPolynomial (Fin n) A :=
      MvPolynomial.scalarRTensorAlgEquiv
    rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv,
      MvPolynomial.ringKrullDim_of_isNoetherianRing] at hd
    rw [hB, MvPolynomial.ringKrullDim_of_isNoetherianRing]
    simpa only [ringKrullDim_eq_zero_of_field, zero_add] using hd



open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem fwSpecDimension {K L : Type} [Field K] [Field L] {B : CommRingCat.{0}}
    (f : Spec B ⟶ Spec (.of K)) (s : Spec (.of L) ⟶ Spec (.of K))
    [LocallyOfFiniteType f] :
    topologicalKrullDim (pullback f s : Scheme.{0}) ≤ topologicalKrullDim (Spec B) := by
  obtain ⟨φ, rfl : Spec.map φ = f⟩ := Spec.homEquiv.symm.surjective f
  obtain ⟨ψ, rfl : Spec.map ψ = s⟩ := Spec.homEquiv.symm.surjective s
  letI : Algebra K B := φ.hom.toAlgebra
  letI : Algebra K L := ψ.hom.toAlgebra
  haveI : Algebra.FiniteType K B := show RingHom.FiniteType φ.hom from
    HasRingHomProperty.Spec_iff.mp (inferInstance : LocallyOfFiniteType (Spec.map φ))
  refine (Scheme.homeoOfIso (pullbackSymmetry (Spec.map φ) (Spec.map ψ))).isInducing.topologicalKrullDim_le.trans ?_
  refine (Scheme.homeoOfIso (pullbackSpecIso K L B)).isInducing.topologicalKrullDim_le.trans ?_
  change topologicalKrullDim (PrimeSpectrum (L ⊗[K] B)) ≤ topologicalKrullDim (PrimeSpectrum B)
  simp only [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  simpa only [ringKrullDim_eq_zero_of_field, zero_add] using fwTensorDimension K L B

theorem fwAffineDimension {K L : Type} [Field K] [Field L] {X : Scheme.{0}} [IsAffine X]
    (f : X ⟶ Spec (.of K)) (s : Spec (.of L) ⟶ Spec (.of K)) [LocallyOfFiniteType f] :
    topologicalKrullDim (pullback f s : Scheme.{0}) ≤ topologicalKrullDim X := by
  let e := asIso (pullback.map f s (X.isoSpec.inv ≫ f) s
    X.isoSpec.hom (𝟙 _) (𝟙 _) (by simp) (by simp))
  refine (Scheme.homeoOfIso e).isInducing.topologicalKrullDim_le.trans ?_
  exact (fwSpecDimension (X.isoSpec.inv ≫ f) s).trans
    (Scheme.homeoOfIso X.isoSpec.symm).isInducing.topologicalKrullDim_le

end Q484.Local

