import Q484.JointCrystal.ManyDirectionNodeRename
import Q484.JointCrystal.ManyDirectionReceivingPoint
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal Q484.Criterion Q484.Readout MvPolynomial
variable {I K V E : Type} [Fintype I] [DecidableEq I] [Field K] [NumberField K]
    [Field E] [CharZero E] {d D : ℕ} (h : Fin d ≃ Letter I) (r : ℕ)
    (p : MvPolynomial (Empty ⊕ Slots I) ℚ) (a : ManyNode I D)
    (lift : I × Fin 5 → V)

theorem manyDirectionNodeTrue (B : I → Frame E) (hb : ∀ i, (B i).det = 1)
    (hz : aeval (manyEntries Empty.elim B) p = 0) :
    ∃ u : I × Fin 5 → E, (∀ i, fiveShears (fun j => u (i,j)) = B i) ∧
      ∀ (τ : K →+* E) (z : V → E), z ∘ lift = u →
      ∀ i : Fin (2*r) → Fin d,
        eval z (MvPolynomial.map τ (rename lift (manyDirectionNodeCompose h r p a K i))) =
          τ (pureCoordinates (2*r) (manyDirection I K ∘ h) i) := by
  obtain ⟨u,hu,hp⟩ := manyDirectionReceivingPoint B hb
  refine ⟨u,hu,?_⟩
  intro τ z he i
  refine manyDirectionNodeRename_true h r p a lift τ z ?_ i
  have hτ : τ.comp (algebraMap ℚ K) = algebraMap ℚ E := by
    exact RingHom.ext fun x => by simp
  rw [he,hτ]
  exact (hp p).trans hz

#print axioms manyDirectionNodeTrue
end Q484.JointCrystal

