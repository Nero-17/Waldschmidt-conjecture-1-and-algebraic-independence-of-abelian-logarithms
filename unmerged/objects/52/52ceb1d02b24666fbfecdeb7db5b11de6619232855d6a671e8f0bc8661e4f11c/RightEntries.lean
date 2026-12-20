import Q484.SignedFull.MarkedFamilyNatural
namespace Q484.HeightGrid
open MvPolynomial Q484.Crystal Q484.Criterion
noncomputable section
variable {Ξ X V F : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]

def entryBasis (_ : Ξ) (k : X × X) : Matrix X X F :=
  Matrix.of fun i j => if k = (i,j) then 1 else 0

theorem weighted_entries (op : Ξ → Matrix X X (MvPolynomial V F)) :
    weightedLetters (entryBasis (F := F)) (fun z k => op z k.1 k.2) Finset.univ = op := by
  funext z
  ext i j : 1
  simp [weightedLetters, entryBasis, Matrix.sum_apply, apply_ite C]

theorem sampled_entries (op : Ξ → Matrix X X (MvPolynomial V F)) (node : V → F) :
    sampledLetters (entryBasis (F := F)) (fun z k => op z k.1 k.2) Finset.univ node =
      fun z => (op z).map (eval node) := by
  funext z
  rw [← weightedLetters_eval, weighted_entries]

theorem sampled_signed_entries {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (row col : J → I)
    (scale : ℕ) (idx : V → Option (MarkIndex I J))
    (op : Ξ → Matrix X X (MvPolynomial V F)) {L : ℕ} (x : MarkParam I J → Fin L) :
    sampledLetters (entryBasis (F := F))
      (fun z k => chartSubstitution row col scale idx (op z k.1 k.2))
      Finset.univ (fun i => gridNode F (x i)) =
      fun z => (op z).map (eval (fun a => (signedSite row col scale idx x a : F))) := by
  funext z
  rw [← weightedLetters_eval]
  change ((weightedLetters (entryBasis (F := F))
    (fun z k => chartSubstitution row col scale idx (op z k.1 k.2))
    Finset.univ z).map _) = _
  rw [← chart_weighted_letters row col scale idx (entryBasis (F := F))
    (fun z k => op z k.1 k.2) Finset.univ z, weighted_entries]
  ext i j : 1
  exact signedSite_eval row col scale idx x _

end
end Q484.HeightGrid

