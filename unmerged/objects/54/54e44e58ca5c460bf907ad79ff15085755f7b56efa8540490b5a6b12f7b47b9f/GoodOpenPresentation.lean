import Q484.HeightFull.GoodOpenKernel
import Q484.HeightFull.GoodOpenTorus
import Q484.HeightFull.KernelPresentation

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Division IntegralTorus
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false

variable {R O I J K Ω : Type} [CommRing R] [CommRing O] [IsDomain O]
  [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [Finite J]
  (G B : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

theorem LocalPresentation.from_good_open_kernel
    (N : ℕ) (P : schemePoints G (Over.mk (𝟙 (Spec (.of K)))))
    (toricMap : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (p : fieldRows G Ω →+ (I → fieldRows B Ω))
    (H : IntermediateField K Ω) [Algebra O H] [IsFractionRing O H]
    (b : R →+* O) (hN : IsUnit (N : O))
    {X Y Z : Over (Spec (.of R))} [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [IsCommMonObj Y] [GrpObj Z] [IsCommMonObj Z] [IsSeparated Y.hom]
    (π : X ⟶ Z) [IsMonHom π] (pr : I → (Z ⟶ Y)) [∀ s, IsMonHom (pr s)]
    (fan : IsLimit (Fan.mk (f := fun _ : I => Y) Z pr))
    (E L : J → Over Z.left) (zero : ∀ j, Z.left ⟶ (E j).left)
    (hz : ∀ j, zero j ≫ (E j).hom = 𝟙 Z.left)
    (i : ∀ j, L j ⟶ E j) [∀ j, IsOpenImmersion (i j).left]
    (complement : ∀ j, Set.range (i j).left = (Set.range (zero j))ᶜ)
    (lp : ∀ j, Over.mk π.left ⟶ L j)
    (lf : IsLimit (Fan.mk (f := L) (Over.mk π.left) lp))
    (charts : ∀ j, ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧ LineChart (E j) (zero j) U)
    (incl : schemeTorus R J ⟶ X) (t : schemeTorus R J ⟶ Over.mk (𝟙 (Spec (.of R))))
    (sq : IsPullback incl t π 1)
    [IsFinite (modelMultiply Y N).left]
    [Etale (modelMultiply ((Over.pullback (invertMultiply R N)).obj Y) N).left] :
    let F := Over.pullback (Spec.map (CommRingCat.ofHom b))
    letI := b.toAlgebra
    ∀ (torusO : (J → Additive Oˣ) →+ integralPoints (F.obj X)),
      (∀ z, (torusO z).toMul = unitSections O J z ≫ torusLift R O J ≫ F.map incl) →
      ∀ (j : integralPoints (F.obj X) →+ fieldRows G H)
        (k : integralPoints (F.obj Y) →+ fieldRows B H),
      (∀ y a, p (towerPoints K H Ω G (j y)) a =
        towerPoints K H Ω B (k (integralProjection (F.map π) (fun s => F.map (pr s)) y a))) →
      (∀ z, towerPoints K H Ω G (j (torusO z)) = toricMap (fun s =>
        Additive.ofMul (Units.map ((algebraMap H Ω).comp (algebraMap O H)).toMonoidHom (z s).toMul))) →
      ∀ r : integralPoints (F.obj X),
      restrictPoints G (fieldPointArrow K Ω) P = towerPoints K H Ω G (j r) →
      ∀ generic : fieldRows B Ω ≃+ schemePoints (F.obj Y) (Over.mk
        (Spec.map (CommRingCat.ofHom ((algebraMap H Ω).comp (algebraMap O H))))),
      (∀ u, generic (towerPoints K H Ω B (k u)) =
        restrictPoints (F.obj Y) (modelArrow ((algebraMap H Ω).comp (algebraMap O H))) u) →
      LocalPresentation G B N P toricMap p H O := by
  intro F torusO tor j k comm toric r integral generic extension
  letI := b.toAlgebra
  let e : schemeTorus O J ≅ F.obj (schemeTorus R J) := torusBaseChangeIso R O J
  have tor' : ∀ z, (torusO z).toMul = unitSections O J z ≫ e.hom ≫ F.map incl := by
    intro z
    exact (tor z).trans (congrArg (fun m => unitSections O J z ≫ m ≫ F.map incl)
      (torusBaseChangeIso_hom R O J).symm)
  have : IsSeparated (F.obj Y).hom := by
    change IsSeparated (pullback.snd Y.hom (Spec.map (CommRingCat.ofHom b)))
    infer_instance
  obtain ⟨⟨fanO⟩, sections, kernel, hfin, het⟩ :=
    goodOpenKernel b π pr fan E L zero hz i complement lp lf charts incl t sq e N hN
  exact LocalPresentation.from_kernel G B N P toricMap p H (F.obj X) (F.obj Y) (F.obj Z)
    (F.map π) (fun s => F.map (pr s)) fanO sections _ _ kernel torusO tor' j k comm toric r
    integral generic extension

end Q484.Height
