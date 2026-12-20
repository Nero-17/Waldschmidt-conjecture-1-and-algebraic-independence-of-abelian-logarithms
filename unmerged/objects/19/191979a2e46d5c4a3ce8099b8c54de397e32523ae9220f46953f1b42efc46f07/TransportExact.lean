import Q484.CrystalFull.TransportPullInjective
import Q484.Crystal.PDOverlapForms
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.Trace.Basic
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential

variable {k K L : Type*} [Field k] [Field K] [Field L] [CharZero k] [Algebra k K] [Algebra k L]

theorem transport_exact_trace (f : K →ₐ[k] L) (fin : letI := f.toRingHom.toAlgebra; Module.Finite K L)
    (ω : KaehlerDifferential k K) (x : L) (h : pdPull f ω = D k L x) :
    letI := f.toRingHom.toAlgebra
    pdPull (IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (D k K (Algebra.trace K L x)) =
      pdPull (IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (Module.finrank K L • ω) := by
  classical
  letI : Algebra K L := f.toRingHom.toAlgebra
  letI : Module.Finite K L := fin
  letI : CharZero K := Algebra.charZero_of_charZero k K
  letI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let g := IsScalarTower.toAlgHom k K (AlgebraicClosure K)
  have aux (σ : L →ₐ[K] AlgebraicClosure K) (w : KaehlerDifferential k K) :
      pdPull (σ.restrictScalars k) (pdPull f w) = pdPull g w := by
    have eq (y : K) : (σ.restrictScalars k) (f y) = g y := σ.commutes y
    have hw : w ∈ Submodule.span K (Set.range (D k K)) := by
      rw [span_range_derivation]
      trivial
    induction hw using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨y,rfl⟩ := ha
      rw [pdPull_D, pdPull_D, eq, pdPull_D]
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, map_add]
    | smul a b _ hb => rw [pdPull_smul, pdPull_smul, eq, hb, pdPull_smul]
  have hs (σ : L →ₐ[K] AlgebraicClosure K) :
      D k (AlgebraicClosure K) (σ x) = pdPull g ω := by
    rw [← aux σ, h, pdPull_D]
    rfl
  change pdPull g (D k K (Algebra.trace K L x)) = pdPull g (Module.finrank K L • ω)
  rw [pdPull_D, map_nsmul]
  change D k (AlgebraicClosure K) (algebraMap K (AlgebraicClosure K) (Algebra.trace K L x)) = _
  rw [trace_eq_sum_embeddings (AlgebraicClosure K), map_sum]
  simp only [hs, Finset.sum_const, Finset.card_univ, AlgHom.card]

theorem transport_exact_in_closure (f : K →ₐ[k] L) (fin : letI := f.toRingHom.toAlgebra; Module.Finite K L)
    (ω : KaehlerDifferential k K) (x : L) (h : pdPull f ω = D k L x) :
    ∃ y, pdPull (IsScalarTower.toAlgHom k K (AlgebraicClosure K)) ω =
      pdPull (IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (D k K y) := by
  letI : Algebra K L := f.toRingHom.toAlgebra
  letI : Module.Finite K L := fin
  have hn : (Module.finrank K L : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := K) (M := L)).ne'
  refine ⟨(Module.finrank K L : k)⁻¹ • Algebra.trace K L x, ?_⟩
  rw [Derivation.map_smul, map_smul, transport_exact_trace f fin ω x h, map_nsmul,
    ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ hn]

theorem transport_exact (f : K →ₐ[k] L) (fin : letI := f.toRingHom.toAlgebra; Module.Finite K L)
    (ω : KaehlerDifferential k K) (x : L) (h : pdPull f ω = D k L x) :
    ∃ y, ω = D k K y := by
  obtain ⟨y,hy⟩ := transport_exact_in_closure f fin ω x h
  exact ⟨y, transportPullInjective _ hy⟩

#print axioms transport_exact
end Q484.CrystalFull

