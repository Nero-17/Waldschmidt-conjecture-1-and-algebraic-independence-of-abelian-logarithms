import Q484.CrystalFull.Deuring72CMGeneric

namespace Q484.CrystalFull
open WeierstrassCurve

theorem deuring72_local_model {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [Field L] [CharZero L] [IsAlgClosed L] [Infinite L] [DecidableEq L]
    (φ : K →+* L) (C : ValuationSubring L) (j : C) (hj : IsAlgebraic ℚ (j : L)) :
    let B := C.comap φ
    ∃ (j₀ : B) (W : WeierstrassCurve B) (_ : W.IsElliptic),
      φ (j₀ : K) = (j : L) ∧ W.c₄^3 = j₀ * W.Δ ∧
      ∀ (T : WeierstrassCurve L) [T.IsElliptic], T.j = (j : L) →
        ∃ v : VariableChange L, v • W.map (φ.comp B.toSubring.subtype) = T := by
  letI : Algebra K L := φ.toAlgebra
  have ha : IsIntegral K (j : L) := hj.isIntegral.tower_top
  have hm : (j : L) ∈ algebraicClosure K L := mem_algebraicClosure_iff.mpr ha.isAlgebraic
  rw [(IsAlgClosed.algebraicClosure_eq_bot_iff K L).mpr inferInstance] at hm
  obtain ⟨a, he⟩ := IntermediateField.mem_bot.mp hm
  change φ a = (j : L) at he
  have haC : a ∈ C.comap φ := by
    change φ a ∈ C
    rw [he]
    exact j.property
  let j₀ : C.comap φ := ⟨a, haC⟩
  obtain ⟨W, hw, eq, pair⟩ := deuring72_generic_pair_curve (L := L) (C.comap φ) j₀
  refine ⟨j₀, W, hw, he, eq, ?_⟩
  intro T _ ht
  exact pair (φ.comp (C.comap φ).toSubring.subtype) T (ht.trans he.symm)

#print axioms deuring72_local_model

end Q484.CrystalFull
