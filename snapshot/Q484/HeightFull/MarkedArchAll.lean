import Q484.HeightFull.MarkedArchBad
namespace Q484.HeightFull
open Q484.Crystal Q484.Height Finset NumberField
open scoped Classical
set_option maxHeartbeats 1200000

variable {L I : Type} [Field L] [NumberField L] [LinearOrder I] [Fintype I]
local notation "J" => (I ⊕ (Bool × Fin 2))

theorem markedArchAll (L : Type) [Field L] [NumberField L] (δ : ℝ)
    (Adm : ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
      (N : ℕ) [NeZero N] (d : ℕ), (Fin d ≃ Col I (PairIndex I)) →
        ∀ ι : Type, ((Fin d → ZMod N) → ι → F) → Prop)
    (localBound : ∀ σ : L →+* ℂ, ∃ D : ℝ, 1 ≤ D ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra L F] (τ : F →+* ℂ),
      τ.comp (algebraMap L F) = σ →
      ∀ (N : ℕ) [NeZero N] (d : ℕ) (e : Fin d ≃ Col I (PairIndex I))
        (ι : Type) (x : (Fin d → ZMod N) → ι → F), Adm F N d e ι x →
      ∃ bad : Finset (Fin d → ZMod N),
        (∀ y, (univ.filter fun a : J → ZMod N × ZMod N => y + orbitShiftRow e a ∈ bad).card *
          ⌊(N:ℝ)^δ⌋₊ ≤ Fintype.card (J → ZMod N × ZMod N)) ∧
        ∀ y ∉ bad, ∀ i, ‖τ (x y i)‖ ≤ Real.exp (4*(D + Real.log (D*N^2)))) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
      (N : ℕ) [NeZero N] (d : ℕ) (e : Fin d ≃ Col I (PairIndex I))
      (ι : Type) (x : (Fin d → ZMod N) → ι → F), Adm F N d e ι x →
      ∃ bad : InfinitePlace F → Finset (Fin d → ZMod N),
        (∀ v y, (univ.filter fun a : J → ZMod N × ZMod N => y + orbitShiftRow e a ∈ bad v).card *
          ⌊(N:ℝ)^δ⌋₊ ≤ Fintype.card (J → ZMod N × ZMod N)) ∧
        ∀ v y, y ∉ bad v → ∀ i, ‖v.embedding (x y i)‖ ≤ Real.exp (4*(D + Real.log (D*N^2))) := by
  choose C hC bound using localBound
  obtain ⟨M,hM⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro F _ _ _ N _ d e ι x hx
  choose bad count estimate using fun v : InfinitePlace F =>
    bound (v.embedding.comp (algebraMap L F)) F v.embedding rfl N d e ι x hx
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

#print axioms markedArchAll
end Q484.HeightFull
