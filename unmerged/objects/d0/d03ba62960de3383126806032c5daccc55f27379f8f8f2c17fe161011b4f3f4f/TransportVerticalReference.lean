import Q484.CrystalFull.TransportReferenceIntegralPair
import Q484.CrystalFull.TransportAvoidKernelMatrix
import Q484.CrystalFull.TransportAvoidKernelCoordinates
namespace Q484.Crystal
variable {O M N : Type*} [CommRing O] [Field M] [Field N] [Algebra O M] [Algebra O N]
set_option maxHeartbeats 2000000

private theorem pair_mem_map (f : M →ₐ[O] N) {x y z : M}
    (h : z ∈ Algebra.adjoin O ({x,y} : Set M)) :
    f z ∈ Algebra.adjoin O ({f x,f y} : Set N) := by
  apply (show Algebra.adjoin O ({x,y} : Set M) ≤
    (Algebra.adjoin O ({f x,f y} : Set N)).comap f from ?_) h
  apply Algebra.adjoin_le
  intro a ha
  change f a ∈ Algebra.adjoin O ({f x,f y} : Set N)
  apply Algebra.subset_adjoin
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha ⊢
  rcases ha with rfl | rfl <;> simp

theorem transport_vertical_reference_map (f : M →ₐ[O] N) {x y P Q D E B : M} {n : ℕ}
    (h : TransportReferenceIntegral O x y P Q D E B n) :
    TransportReferenceIntegral O (f x) (f y) (f P) (f Q) (f D) (f E) (f B) n := by
  obtain ⟨dp,dq,d,e,b,rfl,rfl,rfl,cb,ce,eq,bu,bw,eu,ew⟩ := h
  let a : Algebra.adjoin O ({x,y} : Set M) →ₐ[O] Algebra.adjoin O ({f x,f y} : Set N) :=
    (f.comp (Algebra.adjoin O ({x,y} : Set M)).val).codRestrict _ (fun z => pair_mem_map f z.property)
  let g : Algebra.adjoin O ({x/y,y⁻¹} : Set M) →ₐ[O]
      Algebra.adjoin O ({f x/f y,(f y)⁻¹} : Set N) :=
    (f.comp (Algebra.adjoin O ({x/y,y⁻¹} : Set M)).val).codRestrict _ (fun z => by
      simpa only [map_div₀,map_inv₀] using! pair_mem_map f z.property)
  have z : g ⟨y⁻¹,Algebra.subset_adjoin (by simp)⟩ =
      ⟨(f y)⁻¹,Algebra.subset_adjoin (by simp)⟩ := Subtype.ext (map_inv₀ f y)
  refine transport_reference_integral_make O (f x) (f y) (f P) (f Q) n
    (a d) (g b) (a e) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [map_mul] using! pair_mem_map f dp
  · simpa only [map_mul] using! pair_mem_map f dq
  · rw [← z]
    exact cb.map g.toRingHom
  · have H := ce.map a.toRingHom
    rw [map_mul] at H
    exact H
  · simpa only [map_mul,map_pow,map_inv₀] using! congrArg f eq
  · simpa only [map_mul,map_div₀,map_inv₀] using! pair_mem_map f bu
  · simpa only [map_mul,map_div₀,map_inv₀] using! pair_mem_map f bw
  · simpa only [map_mul,map_div₀,map_inv₀] using! pair_mem_map f eu
  · simpa only [map_mul,map_div₀,map_inv₀] using! pair_mem_map f ew
#print axioms transport_vertical_reference_map
theorem transport_vertical_reference_conj {F : Type*} [Field F] [Algebra F M] [Algebra F N]
    [Algebra O F] [IsScalarTower O F M] [IsScalarTower O F N]
    (f : N ≃ₐ[F] M) (u : M →ₐ[F] M) (v : N →ₐ[F] N)
    (comm : u.comp f.toAlgHom = f.toAlgHom.comp v)
    {x y : M} {X Y : N} (hx : f X = x) (hy : f Y = y)
    {D E B : M} {n : ℕ}
    (h : TransportReferenceIntegral O x y (u x) (u y) D E B n) :
    TransportReferenceIntegral O X Y (v X) (v Y) (f.symm D) (f.symm E) (f.symm B) n := by
  subst x y
  have eq (z : N) : f.symm (u (f z)) = v z := by
    apply f.injective
    rw [AlgEquiv.apply_symm_apply]
    exact DFunLike.congr_fun comm z
  have g := transport_vertical_reference_map (f.symm.toAlgHom.restrictScalars O) h
  change TransportReferenceIntegral O (f.symm (f X)) (f.symm (f Y))
    (f.symm (u (f X))) (f.symm (u (f Y))) (f.symm D) (f.symm E) (f.symm B) n at g
  rw [eq,eq,AlgEquiv.symm_apply_apply,AlgEquiv.symm_apply_apply] at g
  exact g

theorem transport_vertical_graph_coords {F : Type*} [Field F] [IsAlgClosed F]
    [Infinite F] [DecidableEq F] (E : WeierstrassCurve F) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine) (c : F)
    (e : E.toAffine.Point ≃+ (transportVertical c • E).toAffine.Point)
    (h : ∀ P, P ≠ 0 → affineCoords (transportVertical c • E).toAffine (e P) false =
      affineCoords E.toAffine P false ∧ affineCoords (transportVertical c • E).toAffine (e P) true =
      affineCoords E.toAffine P true - c)
    (f : (transportVertical c • E).toAffine.FunctionField ≃ₐ[F] E.toAffine.FunctionField)
    (hf : tracePullEval A e.toAddMonoidHom f.toAlgHom) :
    f (traceGenericX (transportVertical c • E).toAffine) = traceGenericX E.toAffine ∧
    f (traceGenericY (transportVertical c • E).toAffine) =
      traceGenericY E.toAffine - algebraMap F E.toAffine.FunctionField c := by
  have g := transport_marking_generic_coords E (transportVertical c • E) A e (transportVertical c)
    (fun P hp => by simpa [traceChangeX,traceChangeY,transportVertical] using h P hp) f.toAlgHom hf
  simp [transportVertical] at g
  exact g
#print axioms transport_vertical_reference_conj
#print axioms transport_vertical_graph_coords
end Q484.Crystal

