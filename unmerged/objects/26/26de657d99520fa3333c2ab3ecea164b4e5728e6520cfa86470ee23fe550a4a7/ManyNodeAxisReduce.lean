import Q484.JointCrystal.ManyNodeActiveIdeal
import Q484.CompareFull.ExpandAlphabet
namespace Q484.JointCrystal
open Q484.Smooth Q484.CompareFull
open scoped Classical
noncomputable section
variable {β : Type} [DecidableEq β] [Fintype β] {d m k slots : ℕ} [NeZero d]

def manyNodeAxisPick (u : BoundedFrequency d m) : Fin d :=
  if h : ∃ j, u.val = Pi.single j (u.val j) then h.choose else 0

def manyNodeAxisReduce (u : BoundedFrequency d m) : BoundedFrequency d m :=
  ⟨Pi.single (manyNodeAxisPick u) (u.val (manyNodeAxisPick u)), by
    intro j
    by_cases h : j = manyNodeAxisPick u
    · subst j
      simpa using u.property (manyNodeAxisPick u)
    · simp [Pi.single_apply,h]⟩

variable (idx : Fin slots ≃ Fin k × β × Fin d)
theorem manyNodeAxisReduce_active (p : Fin k → β × Fin d) (z : Fin k → ℤ)
    (r : Fin k × β) :
    manyNodeAxisReduce (activeFrequency (m := m) idx p z r) = activeFrequency idx p z r := by
  let u := activeFrequency (m := m) idx p z r
  have h : ∃ j, u.val = Pi.single j (u.val j) := by
    refine ⟨(p r.1).2, ?_⟩
    funext j
    by_cases hj : j = (p r.1).2
    · simp [hj]
    rw [Pi.single_eq_of_ne hj]
    by_cases hz : ∀ a, (z a).natAbs ≤ m
    · have he := manyNodeActiveSingle idx p z r j
      rw [Pi.single_eq_of_ne hj, neg_eq_zero] at he
      exact (activeFrequency_val idx p z hz r j).trans he
    · simp [u,activeFrequency,hz]
  apply Subtype.ext
  change Pi.single (manyNodeAxisPick u) (u.val (manyNodeAxisPick u)) = u.val
  unfold manyNodeAxisPick
  rw [dif_pos h]
  exact h.choose_spec.symm

theorem manyNodeAxisReduce_realize (u : BoundedFrequency d m) (r : Fin k × β) :
    ∃ (p : Fin k → β × Fin d) (z : Fin k → ℤ), (∀ i, (z i).natAbs ≤ m) ∧
      activeFrequency (m := m) idx p z r = manyNodeAxisReduce u := by
  let p := fun _ : Fin k => (r.2,manyNodeAxisPick u)
  let z := fun _ : Fin k => u.val (manyNodeAxisPick u)
  have hz : ∀ i, (z i).natAbs ≤ m := fun _ => u.property _
  refine ⟨p,z,hz,Subtype.ext ?_⟩
  funext j
  rw [activeFrequency_val idx p z hz]
  apply neg_injective
  rw [manyNodeActiveSingle]
  simp [manyNodeAxisReduce,manyNodeActiveValue,p,z,Pi.single_apply] <;> split <;> simp_all

#print axioms manyNodeAxisReduce_active
#print axioms manyNodeAxisReduce_realize
end
end Q484.JointCrystal
