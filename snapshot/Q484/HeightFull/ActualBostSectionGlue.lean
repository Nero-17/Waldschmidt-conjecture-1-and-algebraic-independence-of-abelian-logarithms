import Q484.HeightFull.ActualBostTransferNonSplit

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  (E : VectorExtension A) {T U V : Over (Spec (.of K))}

private theorem sectionTranslateProj (x : U ⟶ E.total) (v : Fin E.degree → Γ(U.left,⊤)) :
    (x * (E.kernel U v).toMul) ≫ E.projection = x ≫ E.projection := by
  have h : E.project U (E.kernel U v) = 0 := (E.exactness U _).mpr ⟨v,rfl⟩
  have e := map_add (E.project U) (Additive.ofMul x) (E.kernel U v)
  rw [h,add_zero] at e
  exact congrArg Additive.toMul e

private theorem sectionTranslateRestrict (a : T ⟶ U) (x : U ⟶ E.total) (v : Γ(U.left,⊤)) :
    a ≫ (x * (E.kernel U (fun _ => v)).toMul) =
      (a ≫ x) * (E.kernel T (fun _ => a.left.appTop v)).toMul := by
  have e := map_add (restrictPoints E.total a) (Additive.ofMul x) (E.kernel U (fun _ => v))
  rw [E.natural] at e
  exact congrArg Additive.toMul e

theorem actualBostSectionGlue {H : Type*} [AddCommGroup H]
    (a : T ⟶ U) (b : T ⟶ V)
    (i : U ⟶ actualArrowTest L A.variety) (j : V ⟶ actualArrowTest L A.variety)
    (cover : IsPushout a b i j)
    (x : U ⟶ E.total) (y : V ⟶ E.total)
    (hx : x ≫ E.projection = i ≫ actualArrowFirst L A.variety)
    (hy : y ≫ E.projection = j ≫ actualArrowFirst L A.variety)
    (z : Γ(T.left,⊤))
    (xy : a ≫ x = (b ≫ y) * (E.kernel T (fun _ => z)).toMul)
    (δ : Γ(T.left,⊤) →+ H)
    (exactness : ∀ q, δ q = 0 → ∃ h : Γ(U.left,⊤), ∃ k : Γ(V.left,⊤),
      a.left.appTop h - b.left.appTop k = q)
    (hz : δ z = 0) : actualBostSection E L := by
  obtain ⟨h,k,hk⟩ := exactness (-z) (by rw [map_neg,hz,neg_zero])
  have e : z + a.left.appTop h = b.left.appTop k := by
    rw [sub_eq_iff_eq_add.mp hk, ← add_assoc, add_neg_cancel, zero_add]
  have glue : a ≫ (x * (E.kernel U (fun _ => h)).toMul) =
      b ≫ (y * (E.kernel V (fun _ => k)).toMul) := by
    rw [sectionTranslateRestrict,sectionTranslateRestrict,xy,mul_assoc]
    have m := map_add (E.kernel T) (fun _ => z) (fun _ => a.left.appTop h)
    have he : (fun _ : Fin E.degree => z) + (fun _ => a.left.appTop h) =
        (fun _ => b.left.appTop k) := funext fun _ => e
    rw [he] at m
    exact congrArg (fun t => (b ≫ y) * Additive.toMul t) m.symm
  refine ⟨cover.desc _ _ glue, ?_⟩
  apply cover.hom_ext
  · rw [← Category.assoc,cover.inl_desc,sectionTranslateProj,hx]
  · rw [← Category.assoc,cover.inr_desc,sectionTranslateProj,hy]

#print axioms actualBostSectionGlue
end Q484.HeightFull
