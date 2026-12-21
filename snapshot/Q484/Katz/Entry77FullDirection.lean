import Q484.SignedFull.DirectFinalJetFrame
import Q484.Katz.Entry77CutPoly

namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal Q484.Signed.Direct Matrix MvPolynomial
noncomputable section
variable {I J F K : Type} [IsEmpty I] [IsEmpty J] [Fintype (Col I J)]
  [DecidableEq (Col I J)] [Field F] [NormedField K]

def entry77FullDirection (I J F : Type) [IsEmpty J] [Fintype (Col I J)]
    [DecidableEq (Col I J)] [Field F] :
    Matrix (Col I J) (Col I J) (MvPolynomial (Fin 2 × Fin 2) F) :=
  (finalJetMatrix F (fun _ : I => ()) () 0 isEmptyElim isEmptyElim 0 0).map
    (rename (Sum.elim (fun _ => (0,0)) Prod.snd))

theorem entry77_full_direction (φ : F →+* K) (B : Matrix (Fin 2) (Fin 2) K) :
    (entry77FullDirection I J F).map (eval₂Hom φ (fun ij => B ij.1 ij.2)) =
      jetMatrix B (0 : MarkIndex I J → K) 0 := by
  have eq : (fun ij : Fin 2 × Fin 2 => B ij.1 ij.2) ∘
      (Sum.elim (fun _ : MarkIndex I J => (0,0)) (Prod.snd (α := Unit))) =
      manyEntries (0 : MarkIndex I J → K) (fun _ : Unit => B) := by
    funext i
    rcases i with (⟨i,_⟩ | j) | ⟨_,_,_⟩
    · exact isEmptyElim i
    · exact isEmptyElim j
    · rfl
  ext i j : 1
  simp only [entry77FullDirection,Matrix.map_apply,eval₂Hom_rename,eq,
    finalJetMatrix_map_entry,jetMatrix,LinearMap.toMatrix'_apply]
  cases i with
  | log t _ => exact isEmptyElim t
  | center t => exact isEmptyElim t
  | _ => rfl

theorem entry77_full_columns (φ : F →+* K) (B : Matrix (Fin 2) (Fin 2) K)
    (x : Col I J → K) :
    let y := (entry77FullDirection I J F).map (eval₂Hom φ (fun ij => B ij.1 ij.2)) *ᵥ x
    y .scalar = x .scalar ∧ (∀ a b, y (.fixed a b) = x (.fixed a b)) ∧
    ∀ a b, y (.moving a b) = (B *ᵥ (fun i => x (.moving i b))) a := by
  rw [entry77_full_direction,jetMatrix,LinearMap.toMatrix'_mulVec]
  exact ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem entry77_full_cut (φ : F →+* K) (B D : Matrix (Fin 2) (Fin 2) K) :
    jetMatrix D (0 : MarkIndex I J → K) 0 *ᵥ
      ((entry77FullDirection I J F).map (eval₂Hom φ (fun ij => B ij.1 ij.2)) *ᵥ
        jetDirection I J K) = entry77PureCut I J B D := by
  rw [entry77_full_direction,jetMatrix,jetMatrix,LinearMap.toMatrix'_mulVec,
    LinearMap.toMatrix'_mulVec]
  funext s
  cases s with
  | log t _ => exact isEmptyElim t
  | center t => exact isEmptyElim t
  | moving a b =>
    have e : (fun i => (B *ᵥ (fun k => (1 : Matrix (Fin 2) (Fin 2) K) k b)) i) =
        fun i => B i b := by
      funext i
      exact congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M i b) (Matrix.mul_one B)
    change (D *ᵥ (fun i => (B *ᵥ (fun k => (1 : Matrix (Fin 2) (Fin 2) K) k b)) i)) a = _
    rw [e]
    rfl
  | _ => rfl

#print axioms entry77_full_direction
#print axioms entry77_full_columns
#print axioms entry77_full_cut
end
end Q484.Katz
