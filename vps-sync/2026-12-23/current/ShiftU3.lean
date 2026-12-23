import ShiftU3Scale
import ShiftU3Labels

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Q484.Readout
open Q484.Geometry

def u3Perm {I : Type} {N : ℕ} (w : I → ZMod N)
    (T : (I → ZMod N) ≃+ (I → ZMod N)) : Equiv.Perm (FullGrid I N) where
  toFun y := (y.1, T y.2.1 + y.1.val • w, fun i => T (y.2.2 i))
  invFun y := (y.1, T.symm (y.2.1 - y.1.val • w), fun i => T.symm (y.2.2 i))
  left_inv := by
    rintro ⟨j, v, S⟩
    refine Prod.ext rfl (Prod.ext ?_ (funext fun i => T.symm_apply_apply (S i)))
    exact (congrArg T.symm (add_sub_cancel_right (T v) (j.val • w))).trans
      (T.symm_apply_apply v)
  right_inv := by
    rintro ⟨j, v, S⟩
    refine Prod.ext rfl (Prod.ext ?_ (funext fun i => T.apply_symm_apply (S i)))
    exact (congrArg (fun z => z + j.val • w) (T.apply_symm_apply (v - j.val • w))).trans
      (sub_add_cancel v (j.val • w))

private theorem u3Rows {G I : Type} [AddCommGroup G] {N : ℕ}
    (P Q : G) (b a : (I → ZMod N) →+ G)
    (w : I → ZMod N) (T : (I → ZMod N) ≃+ (I → ZMod N))
    (h : ∀ (j : Fin N) (v : I → ZMod N) (S : I → I → ZMod N),
        j.val • P + b v = j.val • Q + a (T v + j.val • w) ∧
        ∀ i, b (S i) = a (T (S i))) :
    (∀ y, (gridPoint P b y).val = (gridPoint Q a (u3Perm w T y)).val) ∧
    (∀ y, (gridPoint Q a y).val = (gridPoint P b ((u3Perm w T).symm y)).val) := by
  have f (y : FullGrid I N) :
      (gridPoint P b y).val = (gridPoint Q a (u3Perm w T y)).val := by
    rcases y with ⟨j,v,S⟩
    change (j, j.val • P + b v, fun i => b (S i)) =
      (j, j.val • Q + a (T v + j.val • w), fun i => a (T (S i)))
    exact Prod.ext rfl (Prod.ext (h j v S).1 (funext (h j v S).2))
  refine ⟨f, fun y => ?_⟩
  exact (congrArg (fun z => (gridPoint Q a z).val)
    ((u3Perm w T).apply_symm_apply y).symm).trans (f _).symm

set_option maxHeartbeats 2200000 in
theorem u3 {K Ω L F : Type} [Field K] [Field Ω] [Field L] [Algebra K Ω]
    [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω]
    [NontriviallyNormedField F] [Algebra K F] [CharZero F] [CompleteSpace F]
    [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {A : AbelianVariety K} {I V C : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup C]
    (E : VectorExtension A) (x : E.points) {d : ℕ}
    (D : E.parameters (Fin d)) (good : E.goodParameters D)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (log : E.points →+ (Fin d → F)) (hn : E.normalizedLog p D log)
    {J : Type} [Finite J] (W : J → Set (Fin d → F)) (hW : ∀ j, W j ∈ 𝓝 0) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, log (m • x) ∈ W j) ∧
      log x = (m : F)⁻¹ • log (m • x) ∧
      ∀ (N : ℕ), 0 < N →
      ∀ (k : fieldRows E.total Ω →+ C), Function.Injective k →
      ∀ (e : (I → ℂ) ≃ₗ[ℂ] V) (exp : V →+ C), Function.Surjective exp →
      (∀ z : I → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) →
      ∀ u, exp u = k (restrictPoints E.total (fieldPointArrow K Ω) (m • x)) →
      (∀ b : fieldRows E.total Ω, N • b = 0 → ∃ a, towerPoints K L Ω E.total a = b) →
      (∀ c : C, N • c = 0 → ∃ b, k b = c) →
      (∃ q : fieldRows E.total L, N • towerPoints K L Ω E.total q =
        restrictPoints E.total (fieldPointArrow K Ω) (m • x)) →
      ∃ (Q : fieldRows E.total L) (a : (I → ZMod N) →+ fieldRows E.total L),
        N • towerPoints K L Ω E.total Q = restrictPoints E.total (fieldPointArrow K Ω) (m • x) ∧
        k (towerPoints K L Ω E.total Q) = exp ((N : ℂ)⁻¹ • u) ∧
        (∀ v, k (towerPoints K L Ω E.total (a v)) =
          periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N v) ∧
        Function.Bijective (gridPoint Q a) ∧
        ∀ P : fieldRows E.total L, N • P = N • Q →
        ∀ b : (I → ZMod N) →+ fieldRows E.total L, Function.Injective b →
        (∀ t, N • t = 0 → ∃ v, b v = t) →
        ∃ (w : I → ZMod N) (T : (I → ZMod N) ≃+ (I → ZMod N)),
          (∀ y, (gridPoint P b y).val = (gridPoint Q a (u3Perm w T y)).val) ∧
          (∀ y, (gridPoint Q a y).val = (gridPoint P b ((u3Perm w T).symm y)).val) := by
  obtain ⟨_, _, _, _, _, m, hm, hw, _, hlog⟩ :=
    VectorExtension.u3Scale (K := K) (L := F) E D good p log hn x W hW
  refine ⟨m, hm, hw, hlog, ?_⟩
  intro N hN k hi e exp onto ker u hu cover alg div
  obtain ⟨Q, a, hQ, hq, ha, bij, changeBasis⟩ :=
    u3Labels (K := K) (L := L) (Ω := Ω) (I := I) E x m N hN k hi e exp onto ker u hu cover alg div
  refine ⟨Q, a, hQ, hq, ha, bij, ?_⟩
  intro P hP b hb ob
  obtain ⟨w, T, h⟩ := changeBasis P hP b hb ob
  exact ⟨w, T, u3Rows P Q b a w T h⟩

end Q484.Readout
