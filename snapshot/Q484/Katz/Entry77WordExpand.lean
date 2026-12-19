import Q484.Katz.Entry77RowCut
namespace Q484.Katz
open MvPolynomial
set_option maxHeartbeats 1200000

theorem entry77WordExpand {X Z : Type} [Fintype X] [DecidableEq X] (l : List Z) :
    ∃ (T : Type) (s : X → X → Finset T) (words : X → X → T → List (Z × X × X)),
    ∀ (R : Type) [CommRing R] (A : Z → Matrix X X R) (i j : X),
      ((l.map A).prod) i j =
        entry77Expand (s i j) (fun _ => 1) (words i j) (fun a => A a.1 a.2.1 a.2.2) := by
  classical
  induction l with
  | nil =>
    refine ⟨Unit, fun i j => if i = j then {()} else ∅, fun _ _ _ => [], ?_⟩
    intro R _ A i j
    by_cases h : i = j <;> simp [entry77Expand, h, Matrix.one_apply]
  | cons z l ih =>
    obtain ⟨T,s,words,ih⟩ := ih
    refine ⟨Σ _ : X, T, fun _ j => Finset.univ.sigma (fun k => s k j),
      fun i j t => (z,i,t.1) :: words t.1 j t.2, ?_⟩
    intro R _ A i j
    rw [List.map_cons,List.prod_cons,Matrix.mul_apply]
    simp only [ih R A, entry77Expand, Finset.sum_sigma, List.map_cons, List.prod_cons,
      one_mul, Finset.mul_sum]

theorem entry77WordPair {X Z V F : Type} [Fintype X] [DecidableEq X] [Field F]
    (l : List Z) (A : Z → Matrix X X F) (P : Z → Matrix X X (MvPolynomial V F)) (i j : X) :
    ∃ (T : Type) (s : Finset T) (words : T → List (Z × X × X)),
      (l.map A).prod i j = entry77Expand s (fun _ => (1:F)) words (fun a => A a.1 a.2.1 a.2.2) ∧
      (l.map P).prod i j = entry77Expand s (C ∘ (fun _ => (1:F))) words (fun a => P a.1 a.2.1 a.2.2) := by
  obtain ⟨T,s,words,h⟩ := entry77WordExpand (X := X) l
  refine ⟨T,s i j,words i j,h F A i j,?_⟩
  simpa only [Function.comp_def,map_one] using h (MvPolynomial V F) P i j

#print axioms entry77WordPair
end Q484.Katz

