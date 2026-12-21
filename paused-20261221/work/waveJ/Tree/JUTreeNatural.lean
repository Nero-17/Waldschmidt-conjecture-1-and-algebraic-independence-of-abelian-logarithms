import JUTreeChart
namespace Q484.Curve
variable {k R S K L M : Type*} [Field k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Field K] [Field L] [Field M]
  [Algebra k K] [Algebra k L] [Algebra k M]
  (φ : R →ₐ[k] S) (o : R →ₐ[k] k)
def originPointMap (i : K →ₐ[k] L)
    (p : {f : S →ₐ[k] K // f.comp φ = (Algebra.ofId k K).comp o}) :
    {f : S →ₐ[k] L // f.comp φ = (Algebra.ofId k L).comp o} :=
  ⟨i.comp p.val, by
    apply AlgHom.ext
    intro x
    change i ((p.val.comp φ) x) = algebraMap k L (o x)
    rw [p.property]
    exact i.commutes (o x)⟩
theorem originPointMap_injective (i : K →ₐ[k] L) :
    Function.Injective (originPointMap φ o i) := by
  intro p q h
  apply Subtype.ext
  apply AlgHom.ext
  intro x
  apply i.injective
  exact DFunLike.congr_fun (congrArg Subtype.val h) x
theorem originPointMap_comp (i : K →ₐ[k] L) (j : L →ₐ[k] M)
    (p : {f : S →ₐ[k] K // f.comp φ = (Algebra.ofId k K).comp o}) :
    originPointMap φ o j (originPointMap φ o i p) =
      originPointMap φ o (j.comp i) p := by
  apply Subtype.ext
  apply AlgHom.ext
  intro x
  rfl
theorem origin_fiber_points_natural (i : K →ₐ[k] L)
    (p : {f : S →ₐ[k] K // f.comp φ = (Algebra.ofId k K).comp o}) :
    origin_fiber_points φ o (originPointMap φ o i p) =
      i.comp (origin_fiber_points φ o p) := by
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl
theorem origin_fiber_points_symm_natural (i : K →ₐ[k] L)
    (q : (S ⧸ Ideal.map φ.toRingHom (RingHom.ker o.toRingHom)) →ₐ[k] K) :
    (origin_fiber_points φ o).symm (i.comp q) =
      originPointMap φ o i ((origin_fiber_points φ o).symm q) := by
  apply (origin_fiber_points φ o).injective
  rw [Equiv.apply_symm_apply, origin_fiber_points_natural, Equiv.apply_symm_apply]
end Q484.Curve
