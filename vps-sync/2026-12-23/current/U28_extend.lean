import U28_atg
import JEraseAuxiliary1631
namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor

theorem u28_extend {T : ImageTarget} (ht : T ∈ completeOrdinaryTargetsN6)
    {S A : Type} [Fintype S] (x : S → ℝ × ℝ) (y : S → T.Y)
    (short : ∀ i j, T.dist (y i) (y j) ≤ cartesianLength (x i) (x j))
    (z : A → ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) :
    ∃ p : ℝ × ℝ → T.Y, p ∘ x = y ∧
      u28ExtendedCost T (p ∘ x) D V = u28ExtendedCost T y D V ∧
      (∀ u v, T.dist (p u) (p v) ≤ cartesianLength u v) ∧
      ∀ i j, T.dist (p (Sum.elim x z i)) (p (Sum.elim x z j)) ≤
        cartesianLength (Sum.elim x z i) (Sum.elim x z j) := by
  obtain ⟨m,c,n,metric,geo⟩ := ht.2
  have ext : T.kirszbraun :=
    Q484.Unnumbered.planeExtensionN6 T metric (Q484.Unnumbered.catPlaneN6 geo)
  obtain ⟨p,hp,hshort⟩ := ext S x y short
  exact ⟨p,hp,by rw [hp],hshort,fun i j => hshort _ _⟩

theorem u28_extend_geodesic (comparison : atg34Comparison25)
    {T : ImageTarget} (ht : T ∈ n6CompleteTargets) (segments : geodesics25 T)
    {S : Type} [Fintype S] (x : S → ℝ × ℝ) (y : S → T.Y)
    (short : ∀ i j, T.dist (y i) (y j) ≤ cartesianLength (x i) (x j)) :
    ∃ p : ℝ × ℝ → T.Y, p ∘ x = y ∧ ∀ u v, T.dist (p u) (p v) ≤ cartesianLength u v := by
  have h : T ∈ completeOrdinaryTargetsN6 := catOfTriangle25 comparison T ht segments
  obtain ⟨p,hp,_,hs,_⟩ := u28_extend h x y short x (fun _ => Unit) (fun _ => 1)
  exact ⟨p,hp,hs⟩
#print axioms u28_extend_geodesic
end Q484.Unnumbered20
