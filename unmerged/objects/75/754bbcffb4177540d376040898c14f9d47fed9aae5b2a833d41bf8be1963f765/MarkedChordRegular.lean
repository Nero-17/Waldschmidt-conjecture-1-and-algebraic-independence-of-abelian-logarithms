import Q484.HeightFull.VectorChordRegular
import Q484.HeightFull.GeometricKernel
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
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ T)
    (hs : ∀ i, s i ≫ π = standardMap A e i)

noncomputable def markedSectionValueAt {L : Type} [Field L] [Algebra K L] (i : I) (y : A.pointsOver L)
    (hy : y.toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K i) :
    schemePoints T (Over.mk (fieldSpecMap K L)) :=
  Additive.ofMul (chartPull (ambientEval (e ⁻¹ᵁ U K i) y.toMul hy) ≫ s i)

include sq in
theorem markedChordKernel {D : Over (Spec (.of K))} (z : D ⟶ T) (hz : z ≫ π = 1) :
    ∃ w : Γ(D.left,⊤), ∀ (L : Type) [Field L] [Algebra K L]
      (u : Over.mk (fieldSpecMap K L) ⟶ D),
      ∃ c : Lˣ, u ≫ z = unitPoint K L Unit (fun _ => Additive.ofMul c) ≫ inc ∧
        (c : L) = sectionScalar D L w u := by
  let r : D ⟶ Over.mk (𝟙 (Spec (.of K))) := Over.homMk D.hom (Category.comp_id _)
  let m := sq.lift z r (by rw [hz,MonObj.comp_one])
  let v := (Scheme.ΓSpecIso (.of (torusRing K Unit))).inv (torusVariable ((),true))
  refine ⟨m.left.appTop v,?_⟩
  intro L _ _ u
  obtain ⟨a,ha⟩ := unitPoint_bijective.surjective (u ≫ m)
  refine ⟨(a ()).toMul,?_,?_⟩
  · have h : (fun _ : Unit => Additive.ofMul (a ()).toMul) = a := by funext i; cases i; rfl
    rw [h,ha,Category.assoc]
    unfold m
    rw [sq.lift_fst]
  · rw [sectionScalar_pull,← ha]
    let φ := torusPoint (K := K) (fun j => (a j).toMul)
    change _ = (Scheme.ΓSpecIso (.of L)).hom
      ((Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop v)
    symm
    exact (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ.toRingHom)) v).trans
      ((congrArg φ (ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso (.of (torusRing K Unit))).inv_hom_id (torusVariable ((),true)))).trans
          (torusPoint_var (K := K) (fun j => (a j).toMul) ((),true)))

include sq he hs in
theorem markedChordRegular (a : Fin 3 → I) :
    ∃ P : MvPolynomial (Fin 3 × I) K,
      ∀ (L : Type) [Field L] [Algebra K L] (y : Fin 3 → A.pointsOver L)
        (hy : ∀ r, (y r).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K (a r)),
      y 0 + y 1 = y 2 →
      let b := fun r => markedSectionValueAt e s (a r) (y r) (hy r)
      ∃ c : Lˣ, b 0 + b 1 - b 2 = Additive.ofMul (unitPoint K L Unit
        (fun _ => Additive.ofMul c) ≫ inc) ∧
        (c : L) = MvPolynomial.aeval (fun j : Fin 3 × I =>
          pivotRatios e (a j.1) (y j.1) (hy j.1) j.2) P := by
  obtain ⟨D⟩ := exists_model A (rings A e a) (chartMap A e a)
  let z := fun r => D.p r ≫ s (a r)
  let p : (D.T ⟶ T) →* (D.T ⟶ A.variety) :=
    { toFun := fun x => x ≫ π
      map_one' := MonObj.one_comp (X := D.T) π
      map_mul' := fun x y => MonObj.mul_comp x y π }
  have hp (r) : p (z r) = D.p r ≫ chartMap A e a r := by
    change (D.p r ≫ s (a r)) ≫ π = _
    rw [Category.assoc,hs]
    rfl
  have hz : (z 0 * z 1 / z 2) ≫ π = 1 := by
    change p (z 0 * z 1 / z 2) = 1
    rw [map_div,map_mul,hp,hp,hp]
    exact div_eq_one.mpr (congrArg Additive.toMul D.addition)
  obtain ⟨w,hw⟩ := markedChordKernel π inc sq _ hz
  obtain ⟨P,hP⟩ := D.generated (ratios A e a) (fun r => chartGen A.variety e he (a r)) w
  refine ⟨P,?_⟩
  intro L _ _ y hy hadd b
  let φ : ∀ r, rings A e a r →ₐ[K] L :=
    fun r => ambientEval (e ⁻¹ᵁ U K (a r)) (y r).toMul (hy r)
  have hφ (r : Fin 3) : chartPull (φ r) ≫ chartMap A e a r = (y r).toMul :=
    chartPoint_eq e (a r) (y r) (hy r)
  obtain ⟨u,hu⟩ := D.liftPoints φ (by rw [hφ,hφ,hφ]; exact congrArg Additive.toMul hadd)
  obtain ⟨c,hc,hev⟩ := hw L u
  refine ⟨c,?_,hev.trans ?_⟩
  · rw [← hc]
    have hb (r) : restrictPoints T u (Additive.ofMul (z r)) = b r := by
      change Additive.ofMul (u ≫ D.p r ≫ s (a r)) = _
      rw [← Category.assoc,hu]
      rfl
    change _ = restrictPoints T u (Additive.ofMul (z 0) + Additive.ofMul (z 1) - Additive.ofMul (z 2))
    rw [map_sub,map_add,hb,hb,hb]
  · have h := (congrArg (ev u) hP.symm).trans (ev_aeval u (D.coord (ratios A e a)) P)
    change sectionScalar D.T L w u = MvPolynomial.aeval (fun i => sectionScalar D.T L (D.coord (ratios A e a) i) u) P at h
    rw [funext (model_coord_eval (chartMap A e a) (ratios A e a) D φ u hu)] at h
    exact h

#print axioms markedChordRegular
end Q484.HeightFull

