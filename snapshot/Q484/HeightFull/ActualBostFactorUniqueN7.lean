import Q484.HeightFull.ActualBostFactorRelN7
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  {A : AbelianVariety K} [CharZero K] [IsAlgClosed L]
  {U : VectorExtension (actualBostGeomBaseN7 A L)} {E F : VectorExtension A}

theorem actualBostFactorUniqueN7 (p : ActualBostTestArrowN7 U E)
    (q : ActualBostTestArrowN7 U F) (a : Fin F.degree → L) (hd : E.degree = 1)
    (sq : ∀ (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L))
      (v : Fin U.degree → Γ(T.left,⊤)) (w : Fin E.degree → Γ(T.left,⊤)),
      E.kernel T w = Additive.ofMul (p.app s (U.kernel (actualBostTestN7 s) v).toMul) →
      F.kernel T (fun j => w ⟨0,by omega⟩ * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (a j))) =
        Additive.ofMul (q.app s (U.kernel (actualBostTestN7 s) v).toMul))
    {T : Over (Spec (.of K))} {s : T ⟶ Over.mk (fieldSpecMap K L)}
    {x : T ⟶ E.total} {y y' : T ⟶ F.total}
    (h : actualBostFactorRelN7 p q a hd s x y)
    (h' : actualBostFactorRelN7 p q a hd s x y') : y = y' := by
  obtain ⟨u,w,hx,hy⟩ := h
  obtain ⟨u',w',hx',hy'⟩ := h'
  have eq := hx.symm.trans hx'
  have ep := congrArg (E.project T) eq
  rw [map_add,map_add,show E.project T (E.kernel T w) = 0 from
    (E.exactness T _).mpr ⟨_,rfl⟩,show E.project T (E.kernel T w') = 0 from
    (E.exactness T _).mpr ⟨_,rfl⟩,add_zero,add_zero] at ep
  change Additive.ofMul (p.app s u ≫ E.projection) =
    Additive.ofMul (p.app s u' ≫ E.projection) at ep
  rw [p.proj,p.proj] at ep
  have e : u ≫ U.projection = u' ≫ U.projection := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact congrArg (fun t : Additive (T ⟶ A.variety) => t.toMul.left) ep
    · exact (Over.w (u ≫ U.projection)).trans (Over.w (u' ≫ U.projection)).symm
  let R := actualBostTestN7 s
  have hz : U.project R (Additive.ofMul u' - Additive.ofMul u) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact congrArg Additive.ofMul e.symm
  obtain ⟨v,hv⟩ := (U.exactness R _).mp hz
  have hu : u' = u * (U.kernel R v).toMul := by
    have hh : Additive.ofMul u' = Additive.ofMul u + U.kernel R v := by
      rw [hv,add_comm,sub_add_cancel]
    exact congrArg Additive.toMul hh
  rw [hu,p.mul] at eq
  change Additive.ofMul (p.app s u) + E.kernel T w =
    (Additive.ofMul (p.app s u) + Additive.ofMul (p.app s (U.kernel R v).toMul)) +
      E.kernel T w' at eq
  rw [add_assoc] at eq
  have hw : E.kernel T (w - w') = Additive.ofMul (p.app s (U.kernel R v).toMul) := by
    rw [map_sub,sub_eq_iff_eq_add]
    exact add_left_cancel eq
  have hf := sq T s v (w-w') hw
  let b (t : Fin E.degree → Γ(T.left,⊤)) := fun j : Fin F.degree =>
    t ⟨0,by omega⟩ * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (a j))
  have hb : b (w-w') = b w - b w' := by
    funext j
    simp only [b,Pi.sub_apply,sub_mul]
  change F.kernel T (b (w-w')) = _ at hf
  rw [hb,map_sub,sub_eq_iff_eq_add] at hf
  rw [hu,q.mul] at hy'
  change Additive.ofMul y' =
    (Additive.ofMul (q.app s u) + Additive.ofMul (q.app s (U.kernel R v).toMul)) +
      F.kernel T (b w') at hy'
  rw [add_assoc] at hy'
  change Additive.ofMul y = Additive.ofMul (q.app s u) + F.kernel T (b w) at hy
  rw [hf] at hy
  exact congrArg Additive.toMul (hy.trans hy'.symm)

#print axioms actualBostFactorUniqueN7
end Q484.HeightFull
