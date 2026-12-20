import Q484.Katz.Entry77MarkParam
import Q484.Crystal.ColumnCount
import Q484.CrystalFull.ManyRead
import Q484.HeightFull.ChosenSignedMap
namespace Q484.Katz
open MvPolynomial Q484.JointCrystal Q484.HeightGrid Q484.Crystal
theorem entry77PhysicalDimensions [Fintype (Col Empty Empty)] :
    Fintype.card (Col Empty Empty) = 9 ∧ Fintype.card (Q484.CrystalFull.Letter Unit) = 8 := by
  constructor
  · simp [col_card]
  · simp [Q484.CrystalFull.Letter,Q484.CrystalFull.Slots]

theorem entry77PhysicalPair {L K V U G : Type} [Field L] [NormedField K] [CharZero K]
    {D : V → Type} [∀ v, NormedField (D v)] [∀ v, CharZero (D v)]
    (σ : ∀ v, L →+* D v) (lift : ∀ v, D v →+* K)
    (isom : ∀ v t, ‖lift v t‖ = ‖t‖)
    (T : ∀ v, Matrix (Fin 2) (Fin 2) (D v)) (B : Matrix (Fin 2) (Fin 2) K)
    (same : ∀ v, (T v).map (lift v) = B)
    {d J₀ : ℕ} (a : U → G → (Fin d → ℕ) → L)
    (poly : U → G → (Fin d → ℕ) → MvPolynomial (Fin 2 × Fin 2) L)
    (shift : V → Equiv.Perm G) (small : V → U → Finset G) (prec : ℝ)
    (err : ∀ v u y, y ∉ small v u → ∀ j, (∑ t, j t) ≤ J₀ →
      ‖lift v (σ v (a u y j)) - eval₂Hom ((lift v).comp (σ v)) (fun ij => B ij.1 ij.2)
        (poly u (shift v y) j)‖ ≤ (2:ℝ)^(-40*prec)) :
    ∀ v u y, y ∉ small v u → ∀ j, (∑ t, j t) ≤ J₀ →
      ‖σ v (a u y j) - eval (entry77Pt (T v))
        (MvPolynomial.map (σ v) (rename entry77Idx (poly u (shift v y) j)))‖ ≤ (2:ℝ)^(-40*prec) := by
  intro v u y hy j hj
  have compat : lift v ∘ (entry77Pt (T v) ∘ entry77Idx) = (fun ij : Fin 2 × Fin 2 => B ij.1 ij.2) := by
    rw [← same v]
    rfl
  rw [map_rename, eval_rename, ← isom v, map_sub, chosen_signed_map, compat]
  exact err v u y hy j hj
#print axioms entry77PhysicalPair
#print axioms entry77PhysicalDimensions
end Q484.Katz
