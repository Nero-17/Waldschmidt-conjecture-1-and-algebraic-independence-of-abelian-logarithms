import JTorJoin

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

/-- Translation by an N-torsion tuple permutes the whole torsion grid,
including its identity, and preserves counts of pulled-back events. -/
theorem fw_torsion_translate_filter {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k N : ℕ)
    (T : Finset (Fin k → (Over.mk s ⟶ A.variety)))
    (hT : ∀ t, t ∈ T ↔ ∀ i, t i ^ N = 1)
    (a : Fin k → (Over.mk s ⟶ A.variety)) (ha : ∀ i, a i ^ N = 1)
    (P : (Fin k → (Over.mk s ⟶ A.variety)) → Prop) :
    (T.filter (fun t => P (a * t))).card = (T.filter P).card := by
  classical
  refine Finset.card_bij (fun t _ => a * t) ?_ ?_ ?_
  · intro t ht
    obtain ⟨htT, hp⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨(hT _).mpr (fun i => ?_), hp⟩
    change (a i * t i) ^ N = 1
    rw [mul_pow, ha i, (hT t).mp htT i, one_mul]
  · intro x _ y _ h
    exact mul_left_cancel h
  · intro u hu
    obtain ⟨huT, hp⟩ := Finset.mem_filter.mp hu
    refine ⟨a⁻¹ * u, Finset.mem_filter.mpr ⟨(hT _).mpr (fun i => ?_), ?_⟩,
      mul_inv_cancel_left a u⟩
    · change ((a i)⁻¹ * u i) ^ N = 1
      rw [mul_pow, inv_pow, ha i, inv_one, (hT u).mp huT i, one_mul]
    · simpa only [mul_inv_cancel_left] using hp

end Q484.Local
