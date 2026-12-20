import Q484.CompareFull.ExpandAlphabet
import Q484.HeightFull.ActiveWaveCorrect
namespace Q484.CompareFull
open Q484.Smooth Q484.Tensor Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
variable {k d m slots J : ℕ} {β I G K : Type} [Field K]
  [Fintype β] [DecidableEq β] [Fintype G] [DecidableEq G]
  (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
local notation "R" => (Fin k × β)
local notation "F" => (JetIndex d J × G)
local notation "Rows" => (Y × ((T × (R → G)) × (R → JetIndex d J)))

variable (idx : Fin slots ≃ Fin k × β × Fin d) (pick : I → Fin k → β × Fin d)
  (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
  (right : UnitSign → Matrix
    (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J)))
    (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J))) K)
theorem manyStreamAlphabet (hk : 0 < k) (t₀ : I) (w : I × RawDigit k) :
    (rawExpansion (m := m) idx pick t₀ w).length ≤ k ∧
    rawLetters T Y idx pick left right w =
      ((rawExpansion (m := m) idx pick t₀ w).map (singleLetters T Y left right)).prod := by
  obtain ⟨t,l⟩ := w
  cases l with
  | inr s =>
    simp only [rawExpansion, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    exact ⟨hk,rfl⟩
  | inl z =>
    constructor
    · simp [rawExpansion]
    · let p := pick t
      let U := jointFactors idx p left z
      have hs : ∀ r : R, r.2 ≠ (p r.1).1 → U r = 1 := by
        intro r hr
        simp [U,jointFactors,hr]
      refine (expandShift T Y (fun a => (p a).1) U hs).trans ?_
      unfold rawExpansion
      dsimp only
      simp only [List.map_ofFn, Function.comp_def]
      refine congrArg (fun l : List (Matrix Rows Rows K) => l.prod) ?_
      refine congrArg (fun f : Fin k → Matrix Rows Rows K => List.ofFn f) ?_
      funext a
      simp [Function.comp_def,singleLetters,U,jointFactors,p]
end

variable {K Y : Type} [Field K] [Fintype Y] [DecidableEq Y]

theorem manyStreamLeft (τ : K →+* ℂ) (raw U : Matrix Y Y K) (ideal : Matrix Y Y ℂ)
    {bad : ℕ} {ε : ℝ}
    (hleft : ∃ A E : Matrix Y Y ℂ, raw.map τ = ideal + A + E ∧
      A.rank ≤ bad ∧ ∀ i j, ‖E i j‖ ≤ ε) :
    ∃ A E : Matrix Y Y ℂ, (raw * U).map τ = ideal + A + E ∧
      A.rank ≤ bad + (1-U).rank ∧ ∀ i j, ‖E i j‖ ≤ ε := by
  obtain ⟨A,E,ha,hr,he⟩ := hleft
  refine ⟨A + ((-raw) * (1-U)).map τ,E,?_,?_,he⟩
  · rw [Matrix.neg_mul,Matrix.mul_sub,Matrix.mul_one,neg_sub]
    have h : (raw * U - raw).map τ = (raw * U).map τ - raw.map τ := by
      ext i j
      simp only [Matrix.map_apply,Matrix.sub_apply,map_sub]
    rw [h,ha]
    abel
  · refine (rankSumBound _ _).trans (Nat.add_le_add hr ((mapped_rank_le _ τ).trans
      (Matrix.rank_mul_le_right _ _)))


theorem manyStreamBad {x C : ℝ} {c bad : ℕ} {U : Matrix Y Y K}
    (hx : 1 ≤ x) (hb : (bad:ℝ) ≤ C*(x^30)⁻¹*Fintype.card Y)
    (hU : ((1-U).rank : ℝ)*x^31 ≤ (Fintype.card Y:ℝ)*(2*(c:ℝ))) :
    ((bad+(1-U).rank:ℕ):ℝ) ≤ (C+2*(c:ℝ))*(x^30)⁻¹*Fintype.card Y := by
  rw [Nat.cast_add,add_mul,add_mul]
  refine add_le_add hb ?_
  rw [mul_right_comm,← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < x^30)).mpr
  rw [mul_comm (2*(c:ℝ))]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide : 30 ≤ 31))
    (Nat.cast_nonneg _)).trans hU

#print axioms manyStreamAlphabet
#print axioms manyStreamLeft
#print axioms manyStreamBad
end
end Q484.CompareFull




