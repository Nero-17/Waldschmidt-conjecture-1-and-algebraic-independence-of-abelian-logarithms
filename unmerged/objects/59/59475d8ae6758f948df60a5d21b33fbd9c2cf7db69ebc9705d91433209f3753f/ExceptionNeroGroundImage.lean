import Q484.Crystal.ExceptionNeroPreimage
import Q484.Crystal.ExceptionNeroGround

namespace Q484.Crystal

variable {L K D H U V : Type} [Field L] [Field K] [Algebra L K]
    [AddCommGroup D] [Module L D] [AddCommGroup H] [Module L H]
    [AddCommGroup U] [Module L U] [Module K U]
    [AddCommGroup V] [Module L V] [Module K V]

/-- Finite expansions in independent scalars, with no fixed bound on the
degree of the extension. -/
def exceptionNeroExpansions (K : Type) [Field K] [Algebra L K] [Module K U]
    (ι : D →ₗ[L] U) : Prop :=
  ∀ x : U, ∃ (n : ℕ) (β : Fin n → K) (F : Fin n → D),
    LinearIndependent L β ∧ x = ∑ j, β j • ι (F j)

theorem exceptionNeroGroundImage [IsScalarTower L K U] (ι : D →ₗ[L] U) (κ : H →ₗ[L] V)
    (source : exceptionNeroExpansions K ι) (target : exceptionNeroExpansions K κ)
    (extendRows : ∀ r : H →ₗ[L] L, ∃ ρ : V →ₗ[K] K,
      ∀ h, ρ (κ h) = algebraMap L K (r h))
    (T : U →ₗ[K] V) (t : D →ₗ[L] H) (ht : ∀ d, T (ι d) = κ (t d))
    (W : Submodule K U) (hw : exceptionNeroReadoutRows ι W) :
    exceptionNeroReadoutRows κ (W.map T) := by
  classical
  obtain ⟨A,ρ,r,rows,compat⟩ := hw
  let S := ((W.restrictScalars L).comap ι).map t
  let R := { f : H →ₗ[L] L // S ≤ LinearMap.ker f }
  choose extRow he using extendRows
  refine ⟨R, fun f => extRow f.val, fun f => f.val, ?_, fun f => he f.val⟩
  intro y
  constructor
  · rintro ⟨x,hx,rfl⟩ f
    obtain ⟨n,β,F,ind,hxF⟩ := source x
    rw [hxF] at hx ⊢
    have hall := (exceptionNeroGround ι W ρ r rows compat β ind F).mp hx
    simp only [map_sum, map_smul, ht, he]
    apply Finset.sum_eq_zero
    intro j _
    have hz : f.val (t (F j)) = 0 := f.property (show t (F j) ∈ S from
      ⟨F j, hall j, rfl⟩)
    rw [hz,map_zero,smul_zero]
  · intro hy
    obtain ⟨n,β,F,ind,hF⟩ := target y
    rw [hF] at hy ⊢
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    have hj : F j ∈ S := by
      by_contra hn
      obtain ⟨f,hf,hs⟩ := Submodule.exists_le_ker_of_notMem hn
      have hz : extRow f (∑ i, β i • κ (F i)) = 0 := hy ⟨f,hs⟩
      simp only [map_sum,map_smul,he,smul_eq_mul] at hz
      have eq : ∑ i, f (F i) • β i = 0 := by
        simp only [Algebra.smul_def]
        exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans hz
      exact hf (Fintype.linearIndependent_iff.mp ind (fun i => f (F i)) eq j)
    obtain ⟨d,hd,heq⟩ := hj
    exact ⟨ι d,hd,(ht d).trans (congrArg κ heq)⟩

#print axioms exceptionNeroGroundImage
end Q484.Crystal

