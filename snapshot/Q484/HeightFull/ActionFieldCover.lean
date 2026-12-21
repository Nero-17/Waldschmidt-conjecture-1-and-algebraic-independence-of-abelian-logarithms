import Q484.HeightFull.VectorOpenSquare
import Q484.Geometry.Galois

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {C : AbelianVariety K} {T : Over (Spec (CommRingCat.of K))} [GrpObj T]
    [IsCommMonObj T] {A : Type} [AddCommGroup A]
local notation "H" => schemePoints C.variety (Over.mk (fieldSpecMap K F))
local notation "V" => schemePoints T (Over.mk (fieldSpecMap K F))

theorem actionVectorOpenMono (C : AbelianVariety K) (Uₐ : C.variety.left.Opens) :
    Mono (vectorOpenMap C Uₐ) := by
  constructor
  intro X x y h
  apply Over.OverMorphism.ext
  have hm : Mono (vectorOpenMap C Uₐ).left := inferInstanceAs (Mono Uₐ.ι)
  apply (cancel_mono (vectorOpenMap C Uₐ).left).mp
  exact congrArg (fun w => w.left) h

theorem actionFieldCover (φ : H ≃+ A) (mark : H) (Uₐ : C.variety.left.Opens)
    (sT : vectorOpen C Uₐ ⟶ T) (sF : H → V)
    (hcover : ∀ b, b ≠ 0 → b ≠ mark → b ≠ -mark →
        ∃ u : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C Uₐ,
          u ≫ vectorOpenMap C Uₐ = b.toMul ∧ u ≫ sT = (sF b).toMul) :
    ∀ a, a ∉ ({0,φ mark,-φ mark} : Set A) →
      ∃ u : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C Uₐ,
        φ (Additive.ofMul (u ≫ vectorOpenMap C Uₐ)) = a := by
  intro a ha
  obtain ⟨b,rfl⟩ := φ.surjective a
  have h₀ : b ≠ 0 := fun h => ha (by simp [h])
  have h₁ : b ≠ mark := fun h => ha (by simp [h])
  have h₂ : b ≠ -mark := fun h => ha (by simp [h])
  obtain ⟨u,hu,_⟩ := hcover b h₀ h₁ h₂
  exact ⟨u,by rw [hu]; rfl⟩

#print axioms actionVectorOpenMono
#print axioms actionFieldCover
end Q484.HeightFull
