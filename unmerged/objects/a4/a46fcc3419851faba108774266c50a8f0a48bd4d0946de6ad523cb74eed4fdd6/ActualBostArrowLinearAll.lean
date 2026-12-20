import Q484.HeightFull.ActualBostArrowLinearValue
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Polynomial Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} {E F : VectorExtension A}

private theorem lineLift (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L))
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

theorem actualBostArrowLinearAll [CharZero L] (u : ActualArrowOver E F L) :
    ∃ b : Fin F.degree → L, ∀ (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L))
      (z : Γ(T.left,⊤)), F.kernel T (fun i => z * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i))) =
        Additive.ofMul (u.app s (E.kernel T (fun _ => z)).toMul) := by
  obtain ⟨b,hb⟩ := actualBostArrowLinearValue u
  let B := Over.mk (fieldSpecMap K L)
  let U := Over.mk ((lineSource L).hom ≫ fieldSpecMap K L)
  let r : U ⟶ B := Over.homMk (lineSource L).hom rfl
  let t : Γ(U.left,⊤) := (Scheme.ΓSpecIso (.of L[X])).inv X
  let v : Fin E.degree → Γ(U.left,⊤) := fun _ => t
  have mem : Additive.ofMul (u.app r (E.kernel U v).toMul) ∈ (F.kernel U).range := by
    apply (F.exactness U _).mp
    change Additive.ofMul (u.app r (E.kernel U v).toMul ≫ F.projection) = 0
    rw [u.proj]
    exact (E.exactness U _).mpr ⟨v,rfl⟩
  obtain ⟨w,hw⟩ := mem
  have nat (T : Over (Spec (.of K))) (a : T ⟶ U) :
      F.kernel T (fun i => a.left.appTop (w i)) =
        Additive.ofMul (u.app (a ≫ r) (E.kernel T (fun _ => a.left.appTop t)).toMul) := by
    rw [← F.natural,hw]
    change Additive.ofMul (a ≫ u.app r (E.kernel U v).toMul) = _
    rw [u.natural]
    exact congrArg (fun x : schemePoints E.total T => Additive.ofMul (u.app (a ≫ r) x.toMul)) (E.natural a v)
  have eq (i : Fin F.degree) : w i = t * r.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i)) := by
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of L[X])).hom).1
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (Set.infinite_univ (α := L))
    intro c _
    let a : B ⟶ U := Over.homMk (linePoint c).left (by
      change (linePoint c).left ≫ (lineSource L).hom ≫ fieldSpecMap K L = fieldSpecMap K L
      rw [← Category.assoc, Over.w]
      exact Category.id_comp _)
    have ha : a ≫ r = 𝟙 B := Over.OverMorphism.ext (Over.w (linePoint c))
    have ht : a.left.appTop t = (Scheme.ΓSpecIso (.of L)).inv c :=
      (linePoint_appTop_inv c X).trans (by rw [eval_X])
    have h := nat B a
    rw [ha,ht,← hb c] at h
    have hi := congrFun (F.faithful B h) i
    change eval c _ = eval c _
    rw [← linePoint_appTop_section c (w i), ← linePoint_appTop_section c (t * r.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i)))]
    apply congrArg (fun y => (Scheme.ΓSpecIso (.of L)).hom y)
    change a.left.appTop (w i) = a.left.appTop (t * r.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (b i)))
    have har : a.left ≫ r.left = 𝟙 B.left := congrArg (fun y => y.left) ha
    rw [map_mul,hi,ht,← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,har,Scheme.Hom.id_appTop]
    simp
  refine ⟨b,?_⟩
  intro T s z
  obtain ⟨f,hf,hz⟩ := lineLift T s z
  let a : T ⟶ U := Over.homMk f (by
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

#print axioms actualBostArrowLinearAll
end Q484.HeightFull





