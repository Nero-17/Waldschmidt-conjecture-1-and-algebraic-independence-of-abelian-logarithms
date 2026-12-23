import Q484.Crystal.PointFrob

namespace Q484.CrystalFull
open Q484.Crystal
open scoped Classical

/- U15comm 在 u15ResidueGraphMatrixComm 选出同一固定域 k 和下降曲线 V 后，
用其基数等式及回升等式调用 u15ActualPointFrob，消去 σ、inj、coords。
几何箭头 φ 的点作用 hσ 和晶体上的识别仍由原几何构造提供。 -/
theorem u15ActualPointFrob {Ω : Type*} [Field Ω] [dec : DecidableEq Ω]
    (p a : ℕ) [Fact p.Prime] [CharP Ω p] (_ha : 0 < a)
    (k : Subfield Ω) [Finite k] (hcard : Nat.card k = p ^ a)
    (V : WeierstrassCurve k) (D : WeierstrassCurve Ω) (hD : V.map k.subtype = D) :
    ∃ σ : AddMonoid.End D.toAffine.Point, Function.Injective σ ∧
      ∀ z : D.toAffine.Point, z ≠ 0 → ∀ j,
        affineCoords D.toAffine (σ z) j = (affineCoords D.toAffine z j) ^ Nat.card k := by
  subst D
  have hdec : dec = Classical.typeDecidableEq Ω := Subsingleton.elim _ _
  subst dec
  letI := Fintype.ofFinite k
  have hc : Fintype.card k = p ^ a := (Nat.card_eq_fintype_card.symm.trans hcard)
  have fixed : ∀ x : k, algebraMap k Ω x ^ (p ^ a) = algebraMap k Ω x :=
    residuePower_fixed_of_card p a hc
  refine ⟨pointFrob p a V.toAffine fixed, ?_, ?_⟩
  · exact WeierstrassCurve.Affine.Point.map_injective (W' := V.toAffine)
      (residuePower p a fixed)
  · intro z hz j
    rw [hcard]
    exact pointFrob_coords p a V.toAffine fixed z hz j

#print axioms u15ActualPointFrob
end Q484.CrystalFull
