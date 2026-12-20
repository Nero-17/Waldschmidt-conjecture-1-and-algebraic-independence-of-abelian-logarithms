import Q484.CrystalFull.TransportInfinityEmbedding

namespace Q484.Crystal
open Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 2000000

theorem transport_chart_range (P : k[X][X]) (g : AdjoinRoot P →ₐ[k] K) :
    g.range = Algebra.adjoin k ({g (AdjoinRoot.of P X),g (AdjoinRoot.root P)} : Set K) := by
  let u := g (AdjoinRoot.of P X)
  let v := g (AdjoinRoot.root P)
  let S := Algebra.adjoin k ({u,v} : Set K)
  have eq : g.comp (AdjoinRoot.ofAlgHom k P) = aeval u := Polynomial.algHom_ext (aeval_X _).symm
  have mem (p : k[X]) : g (AdjoinRoot.of P p) ∈ S := by
    change (g.comp (AdjoinRoot.ofAlgHom k P)) p ∈ S
    rw [eq]
    exact Algebra.adjoin_mono (show ({u} : Set K) ⊆ {u,v} by simp)
      (aeval_mem_adjoin_singleton k u)
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    change g a ∈ S
    induction a using AdjoinRoot.induction_on with
    | ih p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add,map_add]
        exact S.add_mem hp hq
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow]
        exact S.mul_mem (mem c) (S.pow_mem (show v ∈ S from Algebra.subset_adjoin (by simp)) n)
  · apply Algebra.adjoin_le
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl|h
    · exact ⟨_,rfl⟩
    obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨_,rfl⟩

theorem transport_infinity_range (W : WeierstrassCurve.Affine k) (hy : traceGenericY W ≠ 0) :
    ∃ g : pdInfinityRing W →ₐ[k] W.FunctionField, Function.Injective g ∧
      g (traceFrobT W) = traceGenericX W / traceGenericY W ∧
      g (traceFrobZ W) = (traceGenericY W)⁻¹ ∧
      g.range = Algebra.adjoin k
        ({traceGenericX W / traceGenericY W,(traceGenericY W)⁻¹} : Set W.FunctionField) := by
  obtain ⟨g,hi,hx,hz⟩ := transport_infinity_embedding W hy
  refine ⟨g,hi,hx,hz,?_⟩
  rw [← hx,← hz]
  exact transport_chart_range (pdInfinityPolynomial W) g

theorem transport_affine_range (W : WeierstrassCurve.Affine k) :
    (IsScalarTower.toAlgHom k W.CoordinateRing W.FunctionField).range =
      Algebra.adjoin k ({traceGenericX W,traceGenericY W} : Set W.FunctionField) :=
  transport_chart_range W.polynomial (IsScalarTower.toAlgHom k W.CoordinateRing W.FunctionField)

end Q484.Crystal
