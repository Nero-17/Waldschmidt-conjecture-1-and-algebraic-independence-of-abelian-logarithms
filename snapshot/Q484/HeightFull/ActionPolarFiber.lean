import Q484.HeightFull.ActionMilneModel

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
variable {K : Type} [Field K] [Algebra K ℂ]
    {C : AbelianVariety K} {T : Over (Spec (CommRingCat.of K))} [GrpObj T] [IsCommMonObj T]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))

theorem actionPolarFiberInj {L : Over C.variety.left} {M : E → Type}
    (raw : ∀ a, M a → (Spec (.of ℂ) ⟶ L.left))
    (base : ∀ a v, raw a v ≫ L.hom = a.toMul.left)
    (fiberwise : ∀ a, Function.Injective (raw a)) :
    Function.Injective (fun p : Σ a, M a => raw p.1 p.2) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  change raw a x = raw b y at h
  have hab : a = b := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    exact (base a x).symm.trans ((congrArg (fun z => z ≫ L.hom) h).trans (base b y))
  subst b
  exact congrArg (Sigma.mk a) (fiberwise a h)

theorem actionPolarFiberRep (π : T ⟶ C.variety) [IsMonHom π]
    {L : Over C.variety.left} {zero : C.variety.left ⟶ L.left}
    (i : Over.mk π.left ⟶ L) (complement : Set.range i.left = (Set.range zero)ᶜ)
    {M : E → Type} [∀ a, AddCommGroup (M a)]
    (raw : ∀ a, M a → (Spec (.of ℂ) ⟶ L.left))
    (fiberSurj : ∀ a : E, ∀ x : Spec (.of ℂ) ⟶ L.left,
      x ≫ L.hom = a.toMul.left → ∃ v, raw a v = x)
    (zeroEq : ∀ a, raw a 0 = a.toMul.left ≫ zero) :
    ∀ y : G, ∀ a, mapFieldPoints (L := ℂ) π y = a →
      ∃ v : M a, v ≠ 0 ∧ y.toMul.left ≫ i.left = raw a v := by
  intro y a ha
  have hw : (y.toMul.left ≫ i.left) ≫ L.hom = a.toMul.left := by
    rw [Category.assoc,Over.w i,← ha]
    rfl
  obtain ⟨v,hv⟩ := fiberSurj a _ hw
  refine ⟨v,?_,hv.symm⟩
  intro hz
  rw [hz,zeroEq] at hv
  have hn : i.left (y.toMul.left (⊥ : PrimeSpectrum ℂ)) ∈ Set.range i.left := ⟨_,rfl⟩
  rw [complement] at hn
  exact hn ⟨a.toMul.left (⊥ : PrimeSpectrum ℂ),
    congrArg (fun z : Spec (.of ℂ) ⟶ L.left => z (⊥ : PrimeSpectrum ℂ)) hv⟩

#print axioms actionPolarFiberInj
#print axioms actionPolarFiberRep
end Q484.HeightFull
