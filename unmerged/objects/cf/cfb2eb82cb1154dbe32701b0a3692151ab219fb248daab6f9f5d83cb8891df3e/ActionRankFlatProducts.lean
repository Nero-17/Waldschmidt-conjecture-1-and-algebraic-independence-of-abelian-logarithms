import Q484.HeightFull.ActionRankTorus
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.MonoidalCategory
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
private theorem flatTorus (R J : Type) [CommRing R] : Module.Flat R (torusRing R J) := by
  classical
  let F := Multiplicative (FreeAbelianGroup J)
  let g : J → F := fun j => Multiplicative.ofAdd (FreeAbelianGroup.of j)
  let a := MonoidAlgebra.of R F
  let u : J → (MonoidAlgebra R F)ˣ := fun j => Units.map a (toUnits (g j))
  let v := torusCoordinates (AlgHom.id R (torusRing R J))
  let w : F →* (torusRing R J)ˣ :=
    (FreeAbelianGroup.lift (fun j => Additive.ofMul (v j))).toMultiplicative
  let b := MonoidAlgebra.lift R (torusRing R J) F ((Units.coeHom _).comp w)
  let c : torusRing R J →ₐ[R] MonoidAlgebra R F := torusPoint u
  have hw (j : J) : w (g j) = v j := by
    change (FreeAbelianGroup.lift (fun i => Additive.ofMul (v i)) (FreeAbelianGroup.of j)).toMul = _
    rw [FreeAbelianGroup.lift_apply_of]
    rfl
  have h : b.comp c = AlgHom.id R (torusRing R J) := by
    apply torusRepresentable.symm.injective
    funext j
    apply Units.ext
    change b (torusPoint u (torusVariable (j,true))) = (v j : torusRing R J)
    rw [torusPoint_var]
    change b (MonoidAlgebra.of R F (g j)) = _
    simp [b, hw]
  apply Module.Flat.of_retract c.toLinearMap b.toLinearMap
  ext z
  exact DFunLike.congr_fun h z
theorem actionRankFlatProducts {R : Type} [CommRing R]
    (X : Over (Spec (.of R))) [Flat X.hom] (J : Type) :
    Flat (𝟙_ (Over (Spec (.of R)))).hom ∧ Flat (X ⊗ X).hom ∧ Flat (schemeTorus R J).hom := by
  refine ⟨?_, ?_, ?_⟩
  · change Flat (𝟙 (Spec (.of R)))
    infer_instance
  · change Flat (pullback.fst X.hom X.hom ≫ X.hom)
    infer_instance
  · change Flat (Spec.map (CommRingCat.ofHom (algebraMap R (torusRing R J))))
    apply HasRingHomProperty.Spec_iff.mpr
    change (algebraMap R (torusRing R J)).Flat
    exact RingHom.flat_algebraMap_iff.mpr (flatTorus R J)
#print axioms actionRankFlatProducts
end Q484.HeightFull
