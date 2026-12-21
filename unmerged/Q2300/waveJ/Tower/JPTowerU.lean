import JMTowerPhysical

namespace Q484.Mixed
open Q484.MovingCompare Q484.Division Q484.Local Q484.Smooth
open NumberField IsDedekindDomain
open scoped NumberField Classical

theorem towerPhysicalGridTransport {F I S : Type} [Field F] [NumberField F]
    [AddCommGroup I] [Fintype I] [DecidableEq I] {d J : ℕ}
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]
    (a : S → I → (Fin d → ℕ) → F)
    (U : Matrix (JetIndex d J × I) (JetIndex d J × I) F)
    (H R : ℝ) (c : ℕ)
    (hu : ((1-U).rank : ℝ) * R^31 ≤
      (Fintype.card (JetIndex d J × I) : ℝ) * (2 * (c:ℝ)))
    (hrecv : ∀ v z i j, ‖algebraMap F (receiveField F q place v)
      ((productJet J (a z) * U) i j)‖ ≤ (2:ℝ)^H) :
    let e := Equiv.prodCongr (Equiv.refl (JetIndex d J)) (Multiplicative.toAdd : Multiplicative I ≃ I)
    let A := fun z => (productJet J (a z)).submatrix e e
    let C := U.submatrix e e
    ((1-C).rank : ℝ) * R^31 ≤
      (Fintype.card (JetIndex d J × Multiplicative I) : ℝ) * (2 * (c:ℝ)) ∧
    ∀ v z i j, ‖algebraMap F (receiveField F q place v) ((A z * C) i j)‖ ≤
      (2:ℝ)^H := by
  intro e A C
  constructor
  · have he : 1 - C = (1 - U).submatrix e e := by
      ext i j
      simp [C, Matrix.one_apply, e.injective.eq_iff]
    rw [he, Matrix.rank_submatrix, Fintype.card_congr e]
    exact hu
  · intro v z i j
    have he : (A z * C) i j = (productJet J (a z) * U) (e i) (e j) := by
      simp only [Matrix.mul_apply, A, C, Matrix.submatrix_apply]
      exact e.sum_comp (fun k => productJet J (a z) (e i) k * U k (e j))
    rw [he]
    exact hrecv v z (e i) (e j)

end Q484.Mixed
