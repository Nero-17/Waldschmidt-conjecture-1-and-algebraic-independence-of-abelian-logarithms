import Q484.Crystal.PairRealFixedShortN7

namespace Q484.Crystal
open Q484.CrystalFull NeroFirstCopy
variable {α F K D : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [Field K] [CharZero K] [Algebra F K] [Ring D] [Algebra ℚ D]

def PairRealMarkInputN7 (R : D →ₐ[ℚ] Frame K) (ζ j : D) (U : α → Frame K)
    (P₀ : Frame ℂ) : Prop :=
  ∀ i : α, ∃ (P : Frame ℂ) (A : Fin 4 → Frame F) (B : Fin 4 → Frame ℚ),
    P.det = 2 * Real.pi * Complex.I ∧ (∀ l, (A l).det = 1) ∧ (∀ l, (B l).det = 1) ∧
    firstFixedWindows (m := 1)
      (fun l => R (firstQuotientArrow (2*ζ+1) j l.2) * U i *
        (((firstQuotientScale l.2 : F) • A l.2).map (algebraMap F K))⁻¹)
      (2 * Real.pi * Complex.I)
      (fun l => (A l.2).map (algebraMap F ℂ) * P * ((B l.2).map (algebraMap ℚ ℂ))⁻¹)
      P₀ (fun l => A l.2) (fun l => B l.2) (algebraMap F K)

set_option maxHeartbeats 1600000 in
theorem pairRealMarkThreeN7 [DecidableEq α]
    (R : D →ₐ[ℚ] Frame K) (ζ j : D) (U : α → Frame K) (P₀ : Frame ℂ)
    (marked : PairRealMarkInputN7 (F := F) R ζ j U P₀) :
    ∀ i : α, let t : Finset α := {i}
      ∃ (r : Fin t.card ≃ ↥t) (P : Fin t.card → Frame ℂ) (P' : Fin t.card × Fin 4 → Frame ℂ)
        (A : Fin t.card × Fin 4 → Frame F) (B : Fin t.card × Fin 4 → Frame ℚ),
        (∀ l, (P l).det = 2 * Real.pi * Complex.I) ∧ (∀ l, (A l).det = 1) ∧
        (∀ l, (B l).det = 1) ∧
        (∀ l, (A l).map (algebraMap F ℂ) * P l.1 = P' l * (B l).map (algebraMap ℚ ℂ)) ∧
        ∃ V : Fin t.card × Fin 4 → Frame K,
          (∀ l, V l * ((firstQuotientScale l.2 : F) • A l).map (algebraMap F K) =
            R (firstQuotientArrow (2*ζ+1) j l.2) * U (r l.1)) ∧
          firstFixedWindows V (2 * Real.pi * Complex.I) P' P₀ A B (algebraMap F K) := by
  intro i t
  obtain ⟨P,A,B,hP,hA,hB,win⟩ := marked i
  have card : t.card = 1 := Finset.card_singleton i
  suffices ∀ n : ℕ, n = 1 →
      ∃ (r : Fin n ≃ ↥t) (P : Fin n → Frame ℂ) (P' : Fin n × Fin 4 → Frame ℂ)
        (A : Fin n × Fin 4 → Frame F) (B : Fin n × Fin 4 → Frame ℚ),
        (∀ l, (P l).det = 2 * Real.pi * Complex.I) ∧ (∀ l, (A l).det = 1) ∧
        (∀ l, (B l).det = 1) ∧
        (∀ l, (A l).map (algebraMap F ℂ) * P l.1 = P' l * (B l).map (algebraMap ℚ ℂ)) ∧
        ∃ V : Fin n × Fin 4 → Frame K,
          (∀ l, V l * ((firstQuotientScale l.2 : F) • A l).map (algebraMap F K) =
            R (firstQuotientArrow (2*ζ+1) j l.2) * U (r l.1)) ∧
          firstFixedWindows V (2 * Real.pi * Complex.I) P' P₀ A B (algebraMap F K) by exact this t.card card
  intro n hn
  subst n
  let r : Fin 1 ≃ ↥t := (finCongr card.symm).trans (Fintype.equivFinOfCardEq
    (show Fintype.card ↥t = t.card from Fintype.card_coe t)).symm
  refine ⟨r,fun _ => P,
    fun l => (A l.2).map (algebraMap F ℂ) * P * ((B l.2).map (algebraMap ℚ ℂ))⁻¹,
    fun l => A l.2,fun l => B l.2,fun _ => hP,fun l => hA l.2,fun l => hB l.2,?_,
    fun l => R (firstQuotientArrow (2*ζ+1) j l.2) * U i *
      (((firstQuotientScale l.2 : F) • A l.2).map (algebraMap F K))⁻¹,?_,win⟩
  · intro l
    have unit : IsUnit ((B l.2).map (algebraMap ℚ ℂ)).det := by
      rw [show ((B l.2).map (algebraMap ℚ ℂ)).det = algebraMap ℚ ℂ (B l.2).det from ((algebraMap ℚ ℂ).map_det _).symm,hB,map_one]
      exact isUnit_one
    rw [Matrix.mul_assoc _ _ ((B l.2).map (algebraMap ℚ ℂ)),
      Matrix.nonsing_inv_mul _ unit,Matrix.mul_one]
  · intro l
    have hi : (r l.1).val = i := Finset.mem_singleton.mp (r l.1).property
    have scale : (firstQuotientScale l.2 : F) ≠ 0 := by
      apply Nat.cast_ne_zero.mpr
      generalize l.2 = a
      fin_cases a <;> decide
    have unit : IsUnit (((firstQuotientScale l.2 : F) • A l.2).map (algebraMap F K)).det := by
      rw [show (((firstQuotientScale l.2 : F) • A l.2).map (algebraMap F K)).det = algebraMap F K ((firstQuotientScale l.2 : F) • A l.2).det from ((algebraMap F K).map_det _).symm,Matrix.det_smul,hA,mul_one]
      exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ scale)).map (algebraMap F K)
    rw [hi,Matrix.mul_assoc _ _ (((firstQuotientScale l.2 : F) • A l.2).map (algebraMap F K)),
      Matrix.nonsing_inv_mul _ unit,Matrix.mul_one]

#print axioms pairRealMarkThreeN7
end Q484.Crystal



