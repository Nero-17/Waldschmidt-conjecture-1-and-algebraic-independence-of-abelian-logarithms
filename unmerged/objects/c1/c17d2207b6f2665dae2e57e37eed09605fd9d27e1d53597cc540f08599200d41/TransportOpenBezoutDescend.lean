import Q484.CrystalFull.TransportIntegralInjectRange
import Q484.CrystalFull.TransportOpenBezoutChart
namespace Q484.Crystal
open Polynomial
universe u
variable {O k M K : Type u} [CommRing O] [Field k] [Field M] [Field K]
  [Algebra O M] [Algebra k K]
set_option maxHeartbeats 2400000

theorem transport_open_descend (A : Subring O) [Algebra A k]
    (P : A[X][X]) {D : Type u} [CommRing D] [Algebra k D] [Algebra A D] [IsScalarTower A k D]
    (i : AdjoinRoot P →ₐ[A] M) (p : AdjoinRoot P →ₐ[A] D) (j : D →ₐ[k] K)
    (R : Subalgebra O M) (f : R →+* K)
    (hc : ∀ r : A, f (algebraMap O R (r:O)) = algebraMap k K (algebraMap A k r))
    (x y : R) (hx : i (AdjoinRoot.of P X) = (x:M)) (hy : i (AdjoinRoot.root P) = (y:M))
    (fx : f x = j (p (AdjoinRoot.of P X))) (fy : f y = j (p (AdjoinRoot.root P))) :
    ∀ (a : R) c, (a:M) = i c → f a = j (p c) := by
  have mem (c : AdjoinRoot P) : i c ∈ R := by
    have h : i.range ≤ R.restrictScalars A := by
      rw [transport_integral_chart_range P i,hx,hy]
      apply Algebra.adjoin_le
      intro z hz
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact x.property
      · exact y.property
    exact h (show i c ∈ i.range from ⟨c,rfl⟩)
  let u := i.toRingHom.codRestrict R mem
  letI : Algebra A K := ((algebraMap k K).comp (algebraMap A k)).toAlgebra
  let l : AdjoinRoot P →ₐ[A] K :=
    { f.comp u with
      commutes' := fun r => by
        have h : u (algebraMap A (AdjoinRoot P) r) = algebraMap O R (r:O) := by
          apply Subtype.ext
          exact i.commutes r
        change f (u _) = _
        rw [h]
        exact hc r }
  let w : AdjoinRoot P →ₐ[A] K :=
    { j.toRingHom.comp p.toRingHom with
      commutes' := fun r => by
        change j (p (algebraMap A (AdjoinRoot P) r)) = _
        rw [p.commutes,IsScalarTower.algebraMap_apply A k D,j.commutes]
        rfl }
  have ex : l (AdjoinRoot.of P X) = w (AdjoinRoot.of P X) := by
    change f (u (AdjoinRoot.of P X)) = _
    rw [show u (AdjoinRoot.of P X) = x from Subtype.ext hx]
    exact fx
  have ey : l (AdjoinRoot.root P) = w (AdjoinRoot.root P) := by
    change f (u (AdjoinRoot.root P)) = _
    rw [show u (AdjoinRoot.root P) = y from Subtype.ext hy]
    exact fy
  have ew : l = w := AdjoinRoot.algHom_ext' (Polynomial.algHom_ext ex) ey
  intro a c ha
  rw [show a = u c from Subtype.ext ha]
  exact DFunLike.congr_fun ew c
#print axioms transport_open_descend
end Q484.Crystal
