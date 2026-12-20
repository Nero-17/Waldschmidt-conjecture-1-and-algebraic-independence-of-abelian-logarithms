import Q484.CrystalFull.TransportVerticalReferenceCast
namespace Q484.Crystal
universe u
variable {O F : Type u} [CommRing O] [Field F] [Algebra O F]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2000000

noncomputable def transportVerticalCastMap {E D Y : WeierstrassCurve F}
    (h : D = Y) (f : D.toAffine.FunctionField ≃ₐ[F] E.toAffine.FunctionField) :
    Y.toAffine.FunctionField ≃ₐ[F] E.toAffine.FunctionField := by
  subst Y
  exact f

theorem transport_vertical_chosen_coords {E D Y : WeierstrassCurve F}
    (h : D = Y) (f : D.toAffine.FunctionField ≃ₐ[F] E.toAffine.FunctionField)
    (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (v : D.toAffine.FunctionField →ₐ[F] D.toAffine.FunctionField)
    (comm : u.comp f.toAlgHom = f.toAlgHom.comp v)
    {x y : E.toAffine.FunctionField}
    (hx : f (traceGenericX D.toAffine) = x) (hy : f (traceGenericY D.toAffine) = y) :
    let m := transportVerticalCastMap h f
    m (traceGenericX Y.toAffine) = x ∧ m (traceGenericY Y.toAffine) = y ∧
    u.comp m.toAlgHom = m.toAlgHom.comp (transportPullCast h v) := by
  subst Y
  exact ⟨hx,hy,comm⟩

private theorem vertical_maps_core (W : WeierstrassCurve.Affine O)
    {M N : Type u} [Field M] [Field N] [Algebra O M] [Algebra O N]
    [Algebra F M] [Algebra F N] (l : M →ₐ[O] N) (u : M →ₐ[F] M) (V : N →ₐ[F] N)
    {x y d e b : M} {X Z : N} {n : ℕ}
    (lx : l x = X) (ly : l y = Z)
    (lcx : l (u x) = V X) (lcy : l (u y) = V Z) :
    TransportReferenceIntegral O x y (u x) (u y) d e b n →
    ∀ (B : pdInfinityRing W) (L R : W.CoordinateRing)
      (i : W.CoordinateRing →ₐ[O] M)
      (g : pdInfinityRing W →ₐ[O] M)
      (j : pdAffineIntersection W →ₐ[O] M),
    (∀ a, j (algebraMap W.CoordinateRing (pdAffineIntersection W) a) = i a) →
    i (traceFrobX W) = x → i (traceFrobY W) = y →
    g (traceFrobT W) = x/y → g (traceFrobZ W) = y⁻¹ →
    g B = b → i L = e → i R = d →
    ∃ (I : W.CoordinateRing →ₐ[O] N)
      (G : pdInfinityRing W →ₐ[O] N)
      (J : pdAffineIntersection W →ₐ[O] N),
    TransportReferenceIntegral O X Z (V X) (V Z) (l d) (l e) (l b) n ∧
    (∀ a, J (algebraMap W.CoordinateRing (pdAffineIntersection W) a) = I a) ∧
    I (traceFrobX W) = X ∧ I (traceFrobY W) = Z ∧
    G (traceFrobT W) = X/Z ∧ G (traceFrobZ W) = Z⁻¹ ∧
    G B = l b ∧ I L = l e ∧ I R = l d ∧
    (∀ a, I a = l (i a)) ∧ (∀ a, G a = l (g a)) ∧ ∀ a, J a = l (j a) := by
  intro given B L R i g j ia ix iy gt gz gb il ir
  have H := transport_vertical_reference_map l given
  rw [lcx,lcy,lx,ly] at H
  refine ⟨l.comp i,l.comp g,l.comp j,H,fun a => congrArg l (ia a),
    (congrArg l ix).trans lx,(congrArg l iy).trans ly,?_,?_,congrArg l gb,
    congrArg l il,congrArg l ir,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  · rw [AlgHom.comp_apply,gt,map_div₀,lx,ly]
  · rw [AlgHom.comp_apply,gz,map_inv₀,ly]

theorem transport_vertical_reference_chosen (W : WeierstrassCurve.Affine O)
    {E D : WeierstrassCurve F} (h : D = W.map (algebraMap O F))
    (f : D.toAffine.FunctionField ≃ₐ[F] E.toAffine.FunctionField)
    (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (v : D.toAffine.FunctionField →ₐ[F] D.toAffine.FunctionField)
    (comm : u.comp f.toAlgHom = f.toAlgHom.comp v)
    {x y : E.toAffine.FunctionField}
    (hx : f (traceGenericX D.toAffine) = x) (hy : f (traceGenericY D.toAffine) = y)
    {d e b : E.toAffine.FunctionField} {n : ℕ} :
    letI : Algebra O E.toAffine.FunctionField :=
      ((algebraMap F E.toAffine.FunctionField).comp (algebraMap O F)).toAlgebra
    TransportReferenceIntegral O x y (u x) (u y) d e b n →
    ∀ (B : pdInfinityRing W) (L R : W.CoordinateRing)
      (i : W.CoordinateRing →ₐ[O] E.toAffine.FunctionField)
      (g : pdInfinityRing W →ₐ[O] E.toAffine.FunctionField)
      (j : pdAffineIntersection W →ₐ[O] E.toAffine.FunctionField),
    (∀ a, j (algebraMap W.CoordinateRing (pdAffineIntersection W) a) = i a) →
    i (traceFrobX W) = x → i (traceFrobY W) = y →
    g (traceFrobT W) = x/y → g (traceFrobZ W) = y⁻¹ →
    g B = b → i L = e → i R = d →
    let Y := W.map (algebraMap O F)
    let X := traceGenericX Y
    let Z := traceGenericY Y
    let V := transportPullCast h v
    let m := (transportVerticalCastMap h f).symm
    ∃ (I : W.CoordinateRing →ₐ[O] Y.FunctionField)
      (G : pdInfinityRing W →ₐ[O] Y.FunctionField)
      (J : pdAffineIntersection W →ₐ[O] Y.FunctionField),
    TransportReferenceIntegral O X Z (V X) (V Z) (m d) (m e) (m b) n ∧
    (∀ a, J (algebraMap W.CoordinateRing (pdAffineIntersection W) a) = I a) ∧
    I (traceFrobX W) = X ∧ I (traceFrobY W) = Z ∧
    G (traceFrobT W) = X/Z ∧ G (traceFrobZ W) = Z⁻¹ ∧
    G B = m b ∧ I L = m e ∧ I R = m d ∧
    (∀ a, I a = m (i a)) ∧ (∀ a, G a = m (g a)) ∧ ∀ a, J a = m (j a) := by
  intro given B L R i g j ia ix iy gt gz gb il ir Y X Z V m
  letI : Algebra O E.toAffine.FunctionField :=
    ((algebraMap F E.toAffine.FunctionField).comp (algebraMap O F)).toAlgebra
  obtain ⟨ex,ey,ec⟩ := transport_vertical_chosen_coords h f u v comm hx hy
  let l : E.toAffine.FunctionField →ₐ[O] Y.FunctionField :=
    { m.toAlgHom.toRingHom with commutes' := fun z => m.commutes (algebraMap O F z) }
  have lx : l x = X := (congrArg m ex.symm).trans (m.apply_symm_apply X)
  have ly : l y = Z := (congrArg m ey.symm).trans (m.apply_symm_apply Z)
  have lc (t : Y.FunctionField) : l (u (m.symm t)) = V t := by
    apply m.symm.injective
    change m.symm (m _) = _
    rw [AlgEquiv.symm_apply_apply]
    exact DFunLike.congr_fun ec t
  have lcx : l (u x) = V X := by rw [← ex]; exact lc X
  have lcy : l (u y) = V Z := by rw [← ey]; exact lc Z
  exact vertical_maps_core W l u V lx ly lcx lcy given B L R i g j ia ix iy gt gz gb il ir
#print axioms transport_vertical_reference_chosen
end Q484.Crystal

