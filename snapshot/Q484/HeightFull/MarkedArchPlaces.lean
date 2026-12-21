import Q484.HeightFull.MarkedArchBad
import Q484.HeightFull.MarkedArchScale
namespace Q484.HeightFull
open Q484.Scales Filter
open Q484.Crystal Q484.Height Finset NumberField
open scoped Classical
set_option maxHeartbeats 1200000

variable {L I : Type} [Field L] [NumberField L] [LinearOrder I] [Fintype I]
local notation "J" => (I ⊕ (Bool × Fin 2))

theorem markedArchPlaces (C : (L →+* ℂ) → ℝ) (hC : ∀ σ, 1 ≤ C σ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
      (N : ℕ) [NeZero N]
      (d : ℕ) (e : Fin d ≃ Col I (PairIndex I))
      (ι : Type) (x : (Fin d → ZMod N) → ι → F) (δ : ℝ),
      (∀ τ : F →+* ℂ, ∃ bad : Finset (Fin d → ZMod N),
        (∀ y, (univ.filter fun a : J → ZMod N × ZMod N => y + orbitShiftRow e a ∈ bad).card *
          ⌊(N:ℝ)^δ⌋₊ ≤ Fintype.card (J → ZMod N × ZMod N)) ∧
        ∀ y ∉ bad, ∀ i, ‖τ (x y i)‖ ≤
          Real.exp (4*(C (τ.comp (algebraMap L F)) + Real.log (C (τ.comp (algebraMap L F))*N^2)))) →
      ∃ bad : InfinitePlace F → Finset (Fin d → ZMod N),
        (∀ v y, (univ.filter fun a : J → ZMod N × ZMod N => y + orbitShiftRow e a ∈ bad v).card *
          ⌊(N:ℝ)^δ⌋₊ ≤ Fintype.card (J → ZMod N × ZMod N)) ∧
        ∀ v y, y ∉ bad v → ∀ i, ‖v.embedding (x y i)‖ ≤ Real.exp (4*(D + Real.log (D*N^2))) := by
  obtain ⟨M,hM⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro F _ _ _ N _ d e ι x δ bound
  choose bad count estimate using fun v : InfinitePlace F => bound v.embedding
  refine ⟨bad,count,?_⟩
  intro v y hy i
  refine (estimate v y hy i).trans (Real.exp_le_exp.mpr ?_)
  let σ := v.embedding.comp (algebraMap L F)
  have h : C σ ≤ max 1 M := (hM (Set.mem_range_self σ)).trans (le_max_right _ _)
  have hc : 0 < C σ := lt_of_lt_of_le zero_lt_one (hC σ)
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  exact mul_le_mul_of_nonneg_left (add_le_add h
    (Real.log_le_log (mul_pos hc (pow_pos hn 2)) (mul_le_mul_of_nonneg_right h (sq_nonneg _))))
    (by norm_num)

theorem markedArchPlacesScale (C : (L →+* ℂ) → ℝ) (hC : ∀ σ, 1 ≤ C σ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {m deg : ℕ → ℕ}, PaperScale m deg →
    ∀ a : ℕ, ∀ᶠ n in atTop, ∀ w : ℕ, 2 ≤ w →
    let N := m n ^ a
    ∃ A : ℝ, 0 ≤ A ∧ A ≤ smoothR (m n)^w ∧ A = 4*(D + Real.log (D*(N:ℝ)^2)) ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F] [NeZero N]
      (d : ℕ) (e : Fin d ≃ Col I (PairIndex I))
      (ι : Type) (x : (Fin d → ZMod N) → ι → F) (δ : ℝ),
      (∀ τ : F →+* ℂ, ∃ bad : Finset (Fin d → ZMod N),
        (∀ y, (univ.filter fun a : J → ZMod N × ZMod N => y + orbitShiftRow e a ∈ bad).card *
          ⌊(N:ℝ)^δ⌋₊ ≤ Fintype.card (J → ZMod N × ZMod N)) ∧
        ∀ y ∉ bad, ∀ i, ‖τ (x y i)‖ ≤
          Real.exp (4*(C (τ.comp (algebraMap L F)) + Real.log (C (τ.comp (algebraMap L F))*N^2)))) →
      ∃ bad : InfinitePlace F → Finset (Fin d → ZMod N),
        (∀ v y, (univ.filter fun a : J → ZMod N × ZMod N => y + orbitShiftRow e a ∈ bad v).card *
          ⌊(N:ℝ)^δ⌋₊ ≤ Fintype.card (J → ZMod N × ZMod N)) ∧
        ∀ v y, y ∉ bad v → ∀ i, ‖v.embedding (x y i)‖ ≤ Real.exp A := by
  obtain ⟨D,hD,places⟩ := markedArchPlaces (I := I) C hC
  refine ⟨D,hD,?_⟩
  intro m deg scale a
  filter_upwards [markedArchScale D hD scale a,scale.m_top.eventually (eventually_gt_atTop 0)]
    with n h hn
  intro w hw N
  have hN : 1 ≤ (N:ℝ) := by
    have hn' : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero a (Nat.ne_of_gt hn))
    exact_mod_cast hn'
  have hp : 0 ≤ Real.log (D*(N:ℝ)^2) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hN))
  refine ⟨_,?_,h w hw,rfl,?_⟩
  · exact mul_nonneg (by norm_num) (add_nonneg (zero_le_one.trans hD) hp)
  intro F _ _ _ _
  exact places F N

#print axioms markedArchPlaces
#print axioms markedArchPlacesScale
end Q484.HeightFull
