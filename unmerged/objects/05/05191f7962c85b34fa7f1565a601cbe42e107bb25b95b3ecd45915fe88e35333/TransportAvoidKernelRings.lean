import Q484.CrystalFull.TransportStandardEmbedding
namespace Q484.Crystal
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 3000000
theorem transport_vertical_rings (W : WeierstrassCurve.Affine k)
    (m : W.FunctionField ≃ₐ[k] K) (x y t : K) (c : k)
    (hx : m (traceGenericX W) = x) (hy : m (traceGenericY W) = t)
    (ht : t = y - algebraMap k K c) (nt : t ≠ 0) :
    let R := Algebra.adjoin k ({x,y} : Set K)
    let S := Algebra.adjoin k ({x/t,t⁻¹} : Set K)
    ∃ (i : W.CoordinateRing ≃ₐ[k] R) (j : pdInfinityRing W ≃ₐ[k] S)
      (f : pdAffineIntersection W →ₐ[k] K),
      Function.Injective f ∧ (i (traceFrobX W) : K) = x ∧ (i (traceFrobY W) : K) = t ∧
      (j (traceFrobT W) : K) = x/t ∧ (j (traceFrobZ W) : K) = t⁻¹ ∧
      (∀ a, f (algebraMap W.CoordinateRing (pdAffineIntersection W) a) = (i a : K)) ∧
      ∀ a, f ((pdOverlapIso W).symm (algebraMap (pdInfinityRing W) (pdInfinityIntersection W) a)) =
        (j a : K) := by
  intro R S
  have ny : traceGenericY W ≠ 0 := fun h => nt (hy.symm.trans (by rw [h,map_zero]))
  obtain ⟨l,hl,he⟩ := transport_overlap_embedding W ny
  let f := m.toAlgHom.comp l
  let a := m.toAlgHom.comp (IsScalarTower.toAlgHom k W.CoordinateRing W.FunctionField)
  let u := IsScalarTower.toAlgHom k (pdInfinityRing W) (pdInfinityIntersection W)
  let b := f.comp ((pdOverlapIso W).symm.toAlgHom.comp u)
  have ha : Function.Injective a := m.injective.comp (IsFractionRing.injective W.CoordinateRing W.FunctionField)
  have hf : Function.Injective f := m.injective.comp hl
  have hb : Function.Injective b := hf.comp ((pdOverlapIso W).symm.injective.comp (transport_infinity_injective W _))
  have eq (z : W.CoordinateRing) : f (algebraMap W.CoordinateRing (pdAffineIntersection W) z) = a z :=
    congrArg m (he z)
  have hz := congrArg f (pdOverlapIso_coordinates W).2.2.2
  have hu := congrArg f (pdOverlapIso_coordinates W).2.2.1
  rw [map_mul,pdLocY,eq,map_one] at hz
  rw [map_mul,pdLocX,eq] at hu
  change m (traceGenericY W) * b (traceFrobZ W) = 1 at hz
  change b (traceFrobT W) = m (traceGenericX W) * b (traceFrobZ W) at hu
  rw [hy] at hz
  have bz := eq_inv_of_mul_eq_one_right hz
  rw [hx,bz,← div_eq_mul_inv] at hu
  have rb : b.range = S := by
    unfold S
    rw [← hu,← bz]
    exact transport_chart_range (pdInfinityPolynomial W) b
  have ra : a.range = R := by
    have h : a.range = Algebra.adjoin k ({m (traceGenericX W),m (traceGenericY W)} : Set K) :=
      transport_chart_range W.polynomial a
    rw [hx,hy] at h
    rw [h]
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro z (rfl|hz')
      · exact Algebra.subset_adjoin (by simp)
      obtain rfl := Set.mem_singleton_iff.mp hz'
      rw [ht]
      exact R.sub_mem (Algebra.subset_adjoin (by simp)) (R.algebraMap_mem c)
    · apply Algebra.adjoin_le
      rintro z (rfl|hz')
      · exact Algebra.subset_adjoin (by simp)
      obtain rfl := Set.mem_singleton_iff.mp hz'
      have ey : y = t + algebraMap k K c := by rw [ht,sub_add_cancel]
      rw [ey]
      exact Subalgebra.add_mem _ (Algebra.subset_adjoin (by simp)) (Subalgebra.algebraMap_mem _ c)
  exact ⟨transportRangeEquiv a ha R ra,transportRangeEquiv b hb S rb,f,hf,hx,hy,hu,bz,eq,fun _ => rfl⟩
#print axioms transport_vertical_rings
end Q484.Crystal
