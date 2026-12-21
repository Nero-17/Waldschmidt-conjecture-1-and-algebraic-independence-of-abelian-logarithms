import Q484.MixedSlots.ThreeGridFixedDataN6
import Q484.Katz.Entry77ShearBounds

namespace Q484.Crystal.NeroFirstCopy
open Q484.HeightGrid Q484.JointCrystal Q484.MixedSlots

theorem fixedUniqueShears {K I L : Type} [Field K]
    (V : I × Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (f : L → I × Fin 4) (h : ∀ a, (V a).det = 1) :
    ∃ Γ : L × Fin 5 → K, (∀ l, fiveShears (fun i => Γ (l,i)) = V (f l)) ∧
      ∀ l l', f l = f l' → ∀ i, Γ (l,i) = Γ (l',i) := by
  choose z hz using fun a => fiveShears_surj (V a) (h a)
  refine ⟨fun p => z (f p.1) p.2, fun l => hz (f l), ?_⟩
  intro l l' he i
  exact congrArg (fun a => z a i) he

theorem fixedUniqueShearsDet {K I L : Type} [Field K]
    (V : I × Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (f : L → I × Fin 4) (Γ : L × Fin 5 → K)
    (h : ∀ l, fiveShears (fun i => Γ (l,i)) = V (f l)) :
    ∀ l, (V (f l)).det = 1 := by
  intro l
  rw [← h l]
  exact fiveShears_det _

#print axioms fixedUniqueShears
#print axioms fixedUniqueShearsDet
end Q484.Crystal.NeroFirstCopy
