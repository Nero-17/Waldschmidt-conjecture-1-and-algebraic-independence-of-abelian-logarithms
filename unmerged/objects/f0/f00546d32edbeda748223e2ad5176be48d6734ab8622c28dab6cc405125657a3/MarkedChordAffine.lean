import Q484.HeightFull.MarkedChordRegular
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddSection
open Q484.Projection.ProjectiveChart Q484.AddGraph Q484.Local Q484.Height Q484.Height.IntegralTorus
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {K I : Type} [Field K] {A : AbelianVariety K}
    {T : Over (Spec (.of K))} [GrpObj T] [IsCommMonObj T]
    (π : T ⟶ A.variety) [IsMonHom π] (inc : schemeTorus K Unit ⟶ T)
    {t : schemeTorus K Unit ⟶ Over.mk (𝟙 (Spec (.of K)))}
    (sq : IsPullback inc t π 1)

include sq in
theorem markedChordAffine {B : Fin 3 → Type} [∀ r, CommRing (B r)] [∀ r, Algebra K (B r)]
    (f : ∀ r, factor (K := K) B r ⟶ A.variety) (s : ∀ r, factor (K := K) B r ⟶ T)
    (hs : ∀ r, s r ≫ π = f r) (x : ∀ r, I → B r)
    (hx : ∀ r, Function.Surjective (MvPolynomial.aeval (R := K) (x r))) :
    ∃ P : MvPolynomial (Fin 3 × I) K,
      ∀ (L : Type) [Field L] [Algebra K L] (φ : ∀ r, B r →ₐ[K] L),
      (chartPull (φ 0) ≫ f 0) * (chartPull (φ 1) ≫ f 1) = chartPull (φ 2) ≫ f 2 →
      let b := fun r => (Additive.ofMul (chartPull (φ r) ≫ s r) : schemePoints T (Over.mk (fieldSpecMap K L)))
      ∃ c : Lˣ, b 0 + b 1 - b 2 = Additive.ofMul (unitPoint K L Unit
        (fun _ => Additive.ofMul c) ≫ inc) ∧
        (c : L) = MvPolynomial.aeval (fun j : Fin 3 × I => φ j.1 (x j.1 j.2)) P := by
  obtain ⟨D⟩ := exists_model A B f
  let z := fun r => D.p r ≫ s r
  let p : (D.T ⟶ T) →* (D.T ⟶ A.variety) :=
    { toFun := fun x => x ≫ π
      map_one' := MonObj.one_comp (X := D.T) π
      map_mul' := fun x y => MonObj.mul_comp x y π }
  have hp (r) : p (z r) = D.p r ≫ f r := by
    change (D.p r ≫ s r) ≫ π = _
    rw [Category.assoc,hs]
  have hz : (z 0 * z 1 / z 2) ≫ π = 1 := by
    change p (z 0 * z 1 / z 2) = 1
    rw [map_div,map_mul,hp,hp,hp]
    exact div_eq_one.mpr (congrArg Additive.toMul D.addition)
  obtain ⟨w,hw⟩ := markedChordKernel π inc sq _ hz
  obtain ⟨P,hP⟩ := D.generated x hx w
  refine ⟨P,?_⟩
  intro L _ _ φ he b
  obtain ⟨u,hu⟩ := D.liftPoints φ he
  obtain ⟨c,hc,hev⟩ := hw L u
  refine ⟨c,?_,hev.trans ?_⟩
  · rw [← hc]
    have hb (r) : restrictPoints T u (Additive.ofMul (z r)) = b r := by
      change Additive.ofMul (u ≫ D.p r ≫ s r) = _
      rw [← Category.assoc,hu]

    change _ = restrictPoints T u (Additive.ofMul (z 0) + Additive.ofMul (z 1) - Additive.ofMul (z 2))
    rw [map_sub,map_add,hb,hb,hb]
  · have h := (congrArg (ev u) hP.symm).trans (ev_aeval u (D.coord x) P)
    change sectionScalar D.T L w u = MvPolynomial.aeval (fun i => sectionScalar D.T L (D.coord x i) u) P at h
    rw [funext (model_coord_eval f x D φ u hu)] at h
    exact h


#print axioms markedChordAffine
end Q484.HeightFull
