import Q484.SingleCrystal.ChainRootActualGround
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height Q484.Crystal Q484.Upper Q484.Readout Q484.Mixed Q484.Height.ComplexFactor
open Q484.Height.MarkedUnit Q484.Height.MarkedProjection Q484.HeightFull Q484.AddSection Q484.AddGraph ManyNodeVectorModel
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart
set_option synthInstance.maxSize 8192
open scoped Classical
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true

theorem chainRootTowerMaps {K F I : Type} [Field K] [Field F] [Algebra K F] [LinearOrder I] [Fintype I]
    {Z B : Over (Spec (.of K))} [GrpObj Z] [IsCommMonObj Z] [GrpObj B] [IsCommMonObj B]
    (P : schemePoints Z (Over.mk (𝟙 (Spec (.of K)))))
    {H : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, H j ⟶ B)
    (r : Z ⟶ (∏ᶜ fun _ : I => B)) (v : Z ⟶ (∏ᶜ H))
    (sq : IsPullback r v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)] [∀ j, IsMonHom (f j)]
    [∀ k, IsMonHom (r ≫ Pi.π (fun _ : I => B) k)] [∀ j, IsMonHom (v ≫ Pi.π H j)]
    [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]
    (mul : ∀ (R : Type) [CommRing R] [Algebra K R] (x y : Rˣ),
      schemeTorusPoints K R Unit (fun _ => x * y) =
        schemeTorusPoints K R Unit (fun _ => x) * schemeTorusPoints K R Unit (fun _ => y))
    (inc : ∀ j, schemeTorus K Unit ⟶ H j) [∀ j, IsMonHom (inc j)] [∀ j, Mono (inc j)]
    (zero : ∀ j, inc j ≫ f j = 1)
    (ex : ∀ j U (a : U ⟶ H j), a ≫ f j = 1 → ∃ b, b ≫ inc j = a)
    (κF : ∀ j, (mapFieldPoints (L:=F) (f j)).ker ≃+ Additive Fˣ)
    (hk : ∀ j a, ((κF j).symm a).val = curveTorusInjection F mul (inc j) a) :
    let π := fun (i : I) => mapFieldPoints (L:=F) (r ≫ Pi.π (fun _ : I => B) i)
    let πT := fun (i : I) (j : upperMarks i) => mapFieldPoints (L:=F) (f ⟨(i,j.val),j.property⟩)
    let liftT := fun (i : I) (j : upperMarks i) => mapFieldPoints (L:=F) (v ≫ Pi.π H ⟨(i,j.val),j.property⟩)
    let κ := fun (i : I) (j : upperMarks i) => κF ⟨(i,j.val),j.property⟩
    let pr₀ := fun (i : I) (j : upperMarks i) => markedGroundMap (f ⟨(i,j.val),j.property⟩)
    let κ₀ := fun (i : I) (j : upperMarks i) =>
      (chainRootKernelRestrict mul inc f zero ex).choose ⟨(i,j.val),j.property⟩
    let x₀ := fun (i : I) (j : upperMarks i) => markedGroundMap (v ≫ Pi.π H ⟨(i,j.val),j.property⟩) P
    let e := restrictPoints B (fieldPointArrow K F)
    let tr := fun (i : I) (j : upperMarks i) => restrictPoints (H ⟨(i,j.val),j.property⟩) (fieldPointArrow K F)
    (∀ i j z, πT i j (liftT i j z) = π i z) ∧
    (∀ i j, tr i j (x₀ i j) = liftT i j (restrictPoints Z (fieldPointArrow K F) P)) ∧
    (∀ i j a, e (pr₀ i j a) = πT i j (tr i j a)) ∧
    (∀ i j u, tr i j ((κ₀ i j).symm (Additive.ofMul u)).val =
      ((κ i j).symm (Additive.ofMul (Units.map (algebraMap K F).toMonoidHom u))).val) := by
  intro π πT liftT κ pr₀ κ₀ x₀ e tr
  exact ⟨(chainRootFiber (F:=F) f r v sq).1,
    fun i j => markedOrbitNatural F (v ≫ Pi.π H ⟨(i,j.val),j.property⟩) P,
    fun i j => markedOrbitNatural F (f ⟨(i,j.val),j.property⟩),
    fun i j => (chainRootKernelRestrict mul inc f zero ex).choose_spec.2 F κF hk ⟨(i,j.val),j.property⟩⟩
#print axioms chainRootTowerMaps
end Q484.JointCrystal

