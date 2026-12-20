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
end Q484.Crystal

