import JAASevenCoord

open Filter Topology
namespace Q484.AddGauss

theorem jabNSeven_inverse_change_basis
    {L V W : Type*} [NontriviallyNormedField L]
    [NormedAddCommGroup V] [NormedSpace L V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace L W]
    {g e : V → V} (hg0 : g 0 = 0)
    (hd : HasStrictFDerivAt g (ContinuousLinearMap.id L V) 0)
    (he : ∀ᶠ x in 𝓝 (0 : V), e (g x) = x)
    (T : V ≃L[L] W) :
    HasStrictFDerivAt (T ∘ e) (T : V →L[L] W) 0 ∧
    HasStrictFDerivAt ((T ∘ e) ∘ T.symm) (ContinuousLinearMap.id L W) 0 := by
  have hi := jaaNSeven_left_inverse_strict hg0 hd he
  have ht : HasStrictFDerivAt (T ∘ e) T.toContinuousLinearMap 0 := by
    have h := (T.toContinuousLinearMap.hasStrictFDerivAt (x := e 0)).comp
      (x := (0 : V)) hi
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  refine ⟨ht, ?_⟩
  have ht' : HasStrictFDerivAt (T ∘ e) T.toContinuousLinearMap (T.symm 0) := by
    rw [map_zero]
    exact ht
  have h := ht'.comp (x := (0 : W))
    (T.symm.toContinuousLinearMap.hasStrictFDerivAt (x := (0 : W)))
  have hcomp : T.toContinuousLinearMap.comp T.symm.toContinuousLinearMap =
      ContinuousLinearMap.id L W := by
    ext x
    exact T.apply_symm_apply x
  rw [hcomp] at h
  exact h

end Q484.AddGauss
