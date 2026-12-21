import JPTowerU

namespace Q484.Mixed
open Q484.Local Q484.Smooth Q484.MovingCompare Q484.Division
open NumberField IsDedekindDomain
open scoped NumberField Classical

theorem towerEvaluatedJetEntries {I D F : Type} [AddCommGroup I] [DecidableEq I]
    [CommRing D] [Field F] {d : ℕ} (J : ℕ) (φ : D →+* F)
    (a : Multiplicative I → (Fin d → ℕ) → D) :
    let e := Equiv.prodCongr (Equiv.refl (JetIndex d J))
      (Multiplicative.toAdd : Multiplicative I ≃ I)
    (productJet J a).map φ =
      (productJet J (fun y : I => fun n => φ (a (Multiplicative.ofAdd y) n))).submatrix e e := by
  intro e
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [productJet_blockDiagonal, productJet_blockDiagonal]
  by_cases h : x = y
  · subst y
    by_cases hij : j.val ≤ i.val <;>
      simp [Matrix.blockDiagonal_apply, e, hij]
  · have ht : Multiplicative.toAdd x ≠ Multiplicative.toAdd y :=
      fun he => h (Multiplicative.toAdd.injective he)
    simp [Matrix.blockDiagonal_apply, e, h, ht, Ne.symm h, Ne.symm ht]

theorem towerEvaluatedJetReceive {I D F S : Type} [AddCommGroup I] [Fintype I]
    [DecidableEq I] [CommRing D] [Field F] [NumberField F] {d J : ℕ}
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]
    (φ : D →+* F) (a : S → Multiplicative I → (Fin d → ℕ) → D)
    (U : Matrix (JetIndex d J × I) (JetIndex d J × I) F)
    (H R : ℝ) (c : ℕ)
    (hu : ((1-U).rank : ℝ) * R^31 ≤
      (Fintype.card (JetIndex d J × I) : ℝ) * (2 * (c:ℝ)))
    (hrecv : ∀ v z i j, ‖algebraMap F (receiveField F q place v)
      ((productJet J (fun y : I => fun n => φ (a z (Multiplicative.ofAdd y) n)) * U) i j)‖ ≤
        (2:ℝ)^H) :
    let e := Equiv.prodCongr (Equiv.refl (JetIndex d J))
      (Multiplicative.toAdd : Multiplicative I ≃ I)
    let C := U.submatrix e e
    ((1-C).rank : ℝ) * R^31 ≤
      (Fintype.card (JetIndex d J × Multiplicative I) : ℝ) * (2 * (c:ℝ)) ∧
    ∀ v z i j, ‖algebraMap F (receiveField F q place v)
      (((productJet J (a z)).map φ * C) i j)‖ ≤ (2:ℝ)^H := by
  intro e C
  have h := towerPhysicalGridTransport q place
    (fun z (y : I) n => φ (a z (Multiplicative.ofAdd y) n)) U H R c hu hrecv
  refine ⟨h.1, ?_⟩
  intro v z i j
  rw [towerEvaluatedJetEntries J φ (a z)]
  exact h.2 v z i j

end Q484.Mixed
