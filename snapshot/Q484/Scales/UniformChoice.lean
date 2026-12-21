import Q484.Scales.Paper

namespace Q484.Scales.PaperScale
open Filter Asymptotics Q484.Main
open scoped Topology

private theorem diagonal_bound (f g : ℕ → ℝ)
    (h : ∀ i : ℕ, ‖f i‖ ≤ ((i:ℝ)+1)⁻¹ * ‖g i‖) :
    f =o[atTop] g := by
  refine isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop ⌈ε⁻¹⌉₊] with i hi
  have he : ε⁻¹ ≤ (i:ℝ)+1 :=
    (Nat.le_ceil _).trans ((Nat.cast_le.mpr hi).trans (by linarith))
  exact (h i).trans (mul_le_mul_of_nonneg_right
    ((inv_le_comm₀ (by positivity) hε).mpr he) (norm_nonneg _))

/-- One scale visiting each member of a countable family cofinally.
The visit times can be selected inside an arbitrary frequent set. -/
theorem diagonal {ι : Type} [Countable ι] [Nonempty ι]
    (m D : ι → ℕ → ℕ) (h : ∀ a, PaperScale (m a) (D a)) (P : ι → ℕ → Prop)
    (hp : ∀ a, ∃ᶠ i in atTop, P a i) :
    ∃ (a : ℕ → ι) (j : ℕ → ℕ),
      PaperScale (fun i => m (a i) (j i)) (fun i => D (a i) (j i)) ∧
      (∀ i, P (a i) (j i)) ∧ (∀ b, ∃ᶠ i in atTop, a i = b) := by
  obtain ⟨e,he⟩ := exists_surjective_nat ι
  let a := fun i => e (Nat.unpair i).1
  have all (i : ℕ) :
      ∃ j, P (a i) j ∧ i ≤ m (a i) j ∧ i ≤ D (a i) j ∧
        ‖Real.log (smoothR (m (a i) j))‖ ≤ ((i:ℝ)+1)⁻¹ * ‖Real.log (D (a i) j:ℝ)‖ ∧
        ‖Real.log (D (a i) j:ℝ)‖ ≤ ((i:ℝ)+1)⁻¹ * ‖Real.log (m (a i) j:ℝ)‖ := by
    have hpos : 0 < ((i:ℝ)+1)⁻¹ := by positivity
    have hs := h (a i)
    exact ((hp (a i)).and_eventually
      ((hs.m_top.eventually (eventually_ge_atTop i)).and
        ((hs.D_top.eventually (eventually_ge_atTop i)).and
          ((hs.log_R.def hpos).and (hs.log_D.def hpos))))).exists
  choose j hj using all
  refine ⟨a,j,⟨tendsto_atTop_mono (fun i => (hj i).2.1) tendsto_id,
    tendsto_atTop_mono (fun i => (hj i).2.2.1) tendsto_id,
    diagonal_bound _ _ (fun i => (hj i).2.2.2.1),
    diagonal_bound _ _ (fun i => (hj i).2.2.2.2)⟩,fun i => (hj i).1,?_⟩
  intro b
  obtain ⟨x,rfl⟩ := he b
  refine frequently_atTop.mpr fun n => ⟨Nat.pair x n,Nat.right_le_pair x n,?_⟩
  simp [a]

/-- Choose countably encoded constants before passing to a scale. -/
theorem uniform {ι : Type} [Countable ι] [Nonempty ι] (P : ι → ℕ → ℕ → Prop)
    (h : ∀ m D, PaperScale m D → ∃ a, ∀ᶠ j in atTop, P a (m j) (D j)) :
    ∃ a, ∀ m D, PaperScale m D → ∀ᶠ j in atTop, P a (m j) (D j) := by
  by_contra! bad
  choose m D hs hf using bad
  obtain ⟨a,j,sc,err,visit⟩ := diagonal m D hs
    (fun b i => ¬ P b (m b i) (D b i)) hf
  obtain ⟨b,good⟩ := h _ _ sc
  obtain ⟨i,hi,hgood⟩ := ((visit b).and_eventually good).exists
  exact err i (hi.symm ▸ hgood)

#print axioms diagonal
#print axioms uniform
end Q484.Scales.PaperScale
