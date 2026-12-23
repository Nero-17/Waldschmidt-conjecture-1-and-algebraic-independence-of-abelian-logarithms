import Q484.Readout.MarkedGrid
import Q484.Readout.GridPoints

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry

private theorem u3Change {G I : Type} [AddCommGroup G] {N : ℕ}
    (Q : G) (a : (I → ZMod N) →+ G) (ha : Function.Injective a)
    (oa : ∀ t, N • t = 0 → ∃ v, a v = t)
    (P : G) (hp : N • P = N • Q)
    (b : (I → ZMod N) →+ G) (hb : Function.Injective b)
    (ob : ∀ t, N • t = 0 → ∃ v, b v = t) :
    ∃ (u : I → ZMod N) (T : (I → ZMod N) ≃+ (I → ZMod N)),
      ∀ (j : Fin N) (v : I → ZMod N) (S : I → I → ZMod N),
        j.val • P + b v = j.val • Q + a (T v + j.val • u) ∧
        ∀ i, b (S i) = a (T (S i)) := by
  have tors (f : (I → ZMod N) →+ G) (v : I → ZMod N) : N • f v = 0 := by
    have h : N • v = 0 := by funext i; simp [Pi.smul_apply, nsmul_eq_mul]
    rw [← map_nsmul, h, map_zero]
  obtain ⟨u, hu⟩ := oa (P - Q) (by rw [smul_sub, hp, sub_self])
  choose t ht using fun v => oa (b v) (tors b v)
  have bij : Function.Bijective t := by
    constructor
    · intro v w h
      exact hb (by rw [← ht, ← ht w, h])
    · intro v
      obtain ⟨w, hw⟩ := ob (a v) (tors a v)
      exact ⟨w, ha ((ht w).trans hw)⟩
  let T : (I → ZMod N) ≃+ (I → ZMod N) :=
    { toEquiv := Equiv.ofBijective t bij
      map_add' := fun v w => ha (show a (t (v + w)) = a (t v + t w) by
        rw [ht, map_add, map_add, ht, ht]) }
  have hT (v) : a (T v) = b v := ht v
  refine ⟨u, T, fun j v S => ⟨?_, fun i => (hT (S i)).symm⟩⟩
  rw [map_add, map_nsmul, hT, hu, smul_sub]
  abel

set_option maxHeartbeats 1800000 in
theorem u3Labels {K Ω L : Type} [Field K] [Field Ω] [Field L] [Algebra K Ω]
    [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω]
    {A : AbelianVariety K} {I V C : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup C]
    (E : VectorExtension A) (x : E.points) (m N : ℕ) (hN : 0 < N)
    (k : fieldRows E.total Ω →+ C) (kinj : Function.Injective k)
    (e : (I → ℂ) ≃ₗ[ℂ] V) (exp : V →+ C) (onto : Function.Surjective exp)
    (ker : ∀ z : I → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (u : V) (hu : exp u = k (restrictPoints E.total (fieldPointArrow K Ω) (m • x)))
    (cover : ∀ b : fieldRows E.total Ω, N • b = 0 → ∃ a, towerPoints K L Ω E.total a = b)
    (alg : ∀ c : C, N • c = 0 → ∃ b, k b = c)
    (div : ∃ q : fieldRows E.total L, N • towerPoints K L Ω E.total q =
      restrictPoints E.total (fieldPointArrow K Ω) (m • x)) :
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
      ∀ (j : Fin N) (v : I → ZMod N) (S : I → I → ZMod N),
        j.val • P + b v = j.val • Q + a (T v + j.val • w) ∧
        ∀ i, b (S i) = a (T (S i)) := by
  obtain ⟨Q, a, hq, ha, hg⟩ := marked_grid_choices E (m • x) (fun _ => N)
    (fun _ => L) k kinj e exp onto ker u hu
    (Eventually.of_forall fun _ => ⟨hN, cover, alg⟩) (Eventually.of_forall fun _ => div)
  obtain ⟨r, h, h', hr, hi, ho⟩ := (hq.and (ha.and hg)).exists
  exact ⟨Q r, a r, hr, h, h', ⟨gridPoint_injective _ _ hi, gridPoint_surjective _ _ ho⟩,
    u3Change (Q r) (a r) hi ho⟩

end Q484.Readout
