import Q484.HeightFull.ActualBostGeomHomN7
import Q484.HeightFull.ActualBostArrowLinearAll
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Polynomial Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} {E F : VectorExtension A}

private theorem geomLineLiftN7 (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L))
    (z : Γ(T.left,⊤)) :
    ∃ f : T.left ⟶ (lineSource L).left, f ≫ (lineSource L).hom = s.left ∧
      f.appTop ((Scheme.ΓSpecIso (.of L[X])).inv X) = z := by
  let j := (Scheme.ΓSpecIso (.of L)).inv ≫ s.left.appTop
  let g := CommRingCat.ofHom (eval₂RingHom j.hom z)
  let f := T.left.toSpecΓ ≫ Spec.map g
  have hf : (Scheme.ΓSpecIso (.of L[X])).inv ≫ f.appTop = g := by
    unfold f
    rw [Scheme.Hom.comp_appTop,← Category.assoc,← Scheme.ΓSpecIso_inv_naturality,
      Scheme.toSpecΓ_appTop,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  refine ⟨f,?_,?_⟩
  · apply (cancel_mono (Spec (.of L)).toSpecΓ).mp
    rw [Scheme.toSpecΓ_naturality,Scheme.toSpecΓ_naturality]
    have he : (f ≫ (lineSource L).hom).appTop = s.left.appTop := by
      apply (cancel_epi (Scheme.ΓSpecIso (.of L)).inv).mp
      rw [Scheme.Hom.comp_appTop,← Category.assoc]
      change ((Scheme.ΓSpecIso (.of L)).inv ≫ (Spec.map (CommRingCat.ofHom (C : L →+* L[X]))).appTop) ≫ f.appTop = j
      rw [← Scheme.ΓSpecIso_inv_naturality,Category.assoc,hf]
      ext c
      simp [g]
    rw [he]
  · change ((Scheme.ΓSpecIso (.of L[X])).inv ≫ f.appTop) X = z
    rw [hf]
    simp [g]

variable {B : AbelianVariety L} {U : VectorExtension B}
  {base : ∀ {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L)),
    (actualBostTestN7 s ⟶ B.variety) →* (T ⟶ A.variety)}

noncomputable def geomDiagN7 (q : ActualBostGeomHomN7 U (@base) F)
    {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L)) (z : Γ(T.left,⊤)) :
    Additive (T ⟶ F.total) :=
  Additive.ofMul (q.app s (U.kernel (actualBostTestN7 s) (fun _ => z)).toMul)

theorem geomDiagNatN7 (q : ActualBostGeomHomN7 U (@base) F)
    {T R : Over (Spec (.of K))} (a : R ⟶ T) (s : T ⟶ Over.mk (fieldSpecMap K L)) (z : Γ(T.left,⊤)) :
    Additive.ofMul (a ≫ (geomDiagN7 q s z).toMul) = geomDiagN7 q (a ≫ s) (a.left.appTop z) := by
  change Additive.ofMul (a ≫ q.app s (U.kernel (actualBostTestN7 s) (fun _ => z)).toMul) = _
  rw [q.natural]
  exact congrArg (fun x : schemePoints U.total (actualBostTestN7 (a ≫ s)) =>
    Additive.ofMul (q.app (a ≫ s) x.toMul)) (U.natural (actualBostRestrictN7 a s) (fun _ => z))

theorem geomDiagAddN7 (q : ActualBostGeomHomN7 U (@base) F)
    {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L)) (z w : Γ(T.left,⊤)) :
    geomDiagN7 q s (z+w) = geomDiagN7 q s z + geomDiagN7 q s w := by
  unfold geomDiagN7
  have h : (fun _ : Fin U.degree => z+w) = (fun _ => z) + (fun _ => w) := rfl
  rw [h,map_add]
  exact congrArg Additive.ofMul (q.mul s _ _)

theorem geomDiagNatsN7 (q : ActualBostGeomHomN7 U (@base) F) (n : ℕ) :
    F.kernel (Over.mk (fieldSpecMap K L))
      (fun i => (Scheme.ΓSpecIso (.of L)).inv (n : L) *
        (Scheme.ΓSpecIso (.of L)).inv (actualBostGeomValueN7 q i)) =
      geomDiagN7 q (𝟙 (Over.mk (fieldSpecMap K L))) ((Scheme.ΓSpecIso (.of L)).inv (n : L)) := by
  let T := Over.mk (fieldSpecMap K L)
  have one : F.kernel T (fun i => (Scheme.ΓSpecIso (.of L)).inv (actualBostGeomValueN7 q i)) =
      geomDiagN7 q (𝟙 T) 1 := Classical.choose_spec (actualBostGeomCoordsN7 q)
  induction n with
  | zero =>
    have h := geomDiagAddN7 q (𝟙 T) 0 0
    rw [zero_add] at h
    have hz : geomDiagN7 q (𝟙 T) 0 = 0 :=
      add_left_cancel (show geomDiagN7 q (𝟙 T) 0 + geomDiagN7 q (𝟙 T) 0 =
        geomDiagN7 q (𝟙 T) 0 + 0 by rw [← h,add_zero])
    rw [Nat.cast_zero,map_zero,hz]
    simp only [zero_mul]
    exact map_zero (F.kernel T)
  | succ n ih =>
    rw [Nat.cast_succ,map_add,map_one,geomDiagAddN7,← ih,← one,← map_add]
    apply congrArg (F.kernel T)
    funext i
    rw [Pi.add_apply,add_mul,one_mul]

theorem actualBostGeomDiagN7 [CharZero L] (q : ActualBostGeomHomN7 U (@base) F)
    (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L)) (z : Γ(T.left,⊤)) :
    F.kernel T (fun i => z * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (actualBostGeomValueN7 q i))) =
      geomDiagN7 q s z := by
  let b := actualBostGeomValueN7 q
  let D := Over.mk (fieldSpecMap K L)
  let V := Over.mk ((lineSource L).hom ≫ fieldSpecMap K L)
  let r : V ⟶ D := Over.homMk (lineSource L).hom rfl
  let t : Γ(V.left,⊤) := (Scheme.ΓSpecIso (.of L[X])).inv X
  have mem : geomDiagN7 q r t ∈ (F.kernel V).range := by
    have hu : (U.kernel (actualBostTestN7 r) (fun _ => t)).toMul ≫ U.projection = 1 := by
      have h := (U.exactness (actualBostTestN7 r) (U.kernel _ (fun _ => t))).mpr ⟨_,rfl⟩
      exact congrArg Additive.toMul h
    apply (F.exactness V _).mp
    change Additive.ofMul (q.app r (U.kernel (actualBostTestN7 r) (fun _ => t)).toMul ≫ F.projection) = 0
    rw [q.proj,hu,map_one]
    rfl
  obtain ⟨w,hw⟩ := mem
  have nat (R : Over (Spec (.of K))) (a : R ⟶ V) :
      F.kernel R (fun i => a.left.appTop (w i)) = geomDiagN7 q (a ≫ r) (a.left.appTop t) := by
    rw [← F.natural,hw]
    exact geomDiagNatN7 q a r t
  have eq (i : Fin F.degree) : w i = t * r.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i)) := by
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of L[X])).hom).1
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (Set.infinite_range_of_injective (Nat.cast_injective (R := L)))
    rintro _ ⟨n,rfl⟩
    let c := (n : L)
    let a : D ⟶ V := Over.homMk (linePoint c).left (by
      change (linePoint c).left ≫ (lineSource L).hom ≫ fieldSpecMap K L = fieldSpecMap K L
      rw [← Category.assoc, Over.w]
      exact Category.id_comp _)
    have ha : a ≫ r = 𝟙 D := Over.OverMorphism.ext (Over.w (linePoint c))
    have ht : a.left.appTop t = (Scheme.ΓSpecIso (.of L)).inv c :=
      (linePoint_appTop_inv c X).trans (by rw [eval_X])
    have h := nat D a
    rw [ha,ht,← geomDiagNatsN7 q n] at h
    have hi := congrFun (F.faithful D h) i
    change eval c _ = eval c _
    rw [← linePoint_appTop_section c (w i), ← linePoint_appTop_section c (t * r.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i)))]
    apply congrArg (fun y => (Scheme.ΓSpecIso (.of L)).hom y)
    change a.left.appTop (w i) = a.left.appTop (t * r.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i)))
    have har : a.left ≫ r.left = 𝟙 D.left := congrArg (fun y => y.left) ha
    rw [map_mul,hi,ht,← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,har,Scheme.Hom.id_appTop]
    simp [b, c]
  obtain ⟨f,hf,hz⟩ := geomLineLiftN7 T s z
  let a : T ⟶ V := Over.homMk f (by
    change f ≫ (lineSource L).hom ≫ fieldSpecMap K L = T.hom
    rw [← Category.assoc,hf]
    exact Over.w s)
  have ha : a ≫ r = s := Over.OverMorphism.ext hf
  have ht : a.left.appTop t = z := hz
  have h := nat T a
  rw [ha,ht] at h
  refine Eq.trans ?_ h
  apply congrArg (F.kernel T)
  funext i
  have har : a.left ≫ r.left = s.left := hf
  rw [eq i,map_mul,ht,← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,har]

theorem actualBostGeomFullN7 [CharZero L] (q : ActualBostGeomHomN7 U (@base) F) (hu : U.degree = 1)
    (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L)) (v : Fin U.degree → Γ(T.left,⊤)) :
    F.kernel T (fun i => v ⟨0,by omega⟩ * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (actualBostGeomValueN7 q i))) =
      Additive.ofMul (q.app s (U.kernel (actualBostTestN7 s) v).toMul) := by
  rw [actualBostGeomDiagN7]
  have h : (fun _ : Fin U.degree => v ⟨0,by omega⟩) = v := by
    funext i
    apply congrArg v
    apply Fin.ext
    change 0 = i.val
    omega
  unfold geomDiagN7
  rw [h]

#print axioms actualBostGeomFullN7
end Q484.HeightFull

