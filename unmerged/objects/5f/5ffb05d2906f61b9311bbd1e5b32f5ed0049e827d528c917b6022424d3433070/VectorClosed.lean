import Q484.Projection.VeroneseGlue
import Q484.Projection.VeroneseClosed
import Q484.Projection.VeroneseProper

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Q484.Projection.Veronese
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000

theorem vectorClosed {K I : Type} [Field K] (A : AbelianVariety K)
    (j : I → Fin 3) (V : I → A.variety.left.Opens) (coverV : iSup V = ⊤)
    (f : ∀ i, (V i).toScheme ⟶ (U K (j i)).toScheme)
    (aff : ∀ i, IsAffineOpen (V i))
    (surj : ∀ i, Function.Surjective (f i).appTop)
    (base : ∀ i, f i ≫ (U K (j i)).ι ≫ projection (Fin 3) K = (V i).ι ≫ A.variety.hom)
    (overlap : ∀ i k, (V i).ι ⁻¹ᵁ V k = (f i ≫ (U K (j i)).ι) ⁻¹ᵁ U K (j k))
    (compat : ∀ i k (T : Scheme.{0}) (t : T ⟶ (V i).toScheme) (u : T ⟶ (V k).toScheme),
      t ≫ (V i).ι = u ≫ (V k).ι →
      t ≫ f i ≫ (U K (j i)).ι = u ≫ f k ≫ (U K (j k)).ι) :
    ∃ e : A.variety.left ⟶ space (Fin 3) K, IsClosedImmersion e ∧
      e ≫ projection (Fin 3) K = A.variety.hom ∧
      (∀ i, e ⁻¹ᵁ U K (j i) = V i) ∧
      ∀ i, (V i).ι ≫ e = f i ≫ (U K (j i)).ι := by
  obtain ⟨e,he⟩ := glue V coverV (fun i => f i ≫ (U K (j i)).ι) compat
  have hb : e ≫ projection (Fin 3) K = A.variety.hom := by
    apply Q484.Projection.Veronese.hom_ext V coverV
    intro i
    rw [← Category.assoc,he,Category.assoc,base]
  have hv (i) : e ⁻¹ᵁ U K (j i) = V i := by
    symm
    apply preimage_eq V coverV
    intro k
    rw [he,overlap]
  refine ⟨e,?_,hb,hv,he⟩
  apply closedImmersion_of_cover_image e (isClosedMap_of_abelian A e hb) (fun i => U K (j i))
  · intro x
    have hx : x ∈ iSup V := by rw [coverV]; trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨i,show x ∈ e ⁻¹ᵁ U K (j i) by rw [hv]; exact hi⟩
  · intro i
    haveI : IsAffine (V i).toScheme := aff i
    haveI : IsAffine (U K (j i)).toScheme := affine_U K (j i)
    haveI : IsClosedImmersion (f i) := IsClosedImmersion.of_surjective_of_isAffine _ (surj i)
    have eq : e ∣_ U K (j i) = (A.variety.left.isoOfEq (hv i)).hom ≫ f i := by
      rw [← cancel_mono (U K (j i)).ι,morphismRestrict_ι,Category.assoc,← he,
        ← Category.assoc,Scheme.isoOfEq_hom_ι]
    rw [eq]
    infer_instance

#print axioms vectorClosed
end Q484.HeightFull
