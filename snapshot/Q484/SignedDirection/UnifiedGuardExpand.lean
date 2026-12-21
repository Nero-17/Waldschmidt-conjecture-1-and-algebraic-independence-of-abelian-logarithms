import Q484.SignedDirection.UnifiedGuardWide
import Q484.Katz.Entry77RowCut

namespace Q484.Height
open Q484.Katz Q484.HeightFull Q484.Mixed MvPolynomial
open scoped Classical
noncomputable section
variable {P K F : Type} [Field K] [Field F] [Algebra K F]

def guardWord (den : Unit → P) (t : Unit × P →₀ ℕ) : List (Unit × P) :=
  ((),den ()) :: t.support.toList.flatMap (fun i => List.replicate (t i) i)

def guardPure (den : Unit → P) (p : Unit → P → F) (i : Unit × P) :=
  p i.1 i.2 / p i.1 (den i.1)

private theorem guardWord_prod {A : Type} (x : A → F) (t : A →₀ ℕ) (l : List A) :
    ((l.flatMap (fun i => List.replicate (t i) i)).map x).prod =
      (l.map (fun i => x i ^ t i)).prod := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.flatMap_cons,List.map_append,List.prod_append,
      List.map_replicate,List.prod_replicate,ih,List.map_cons,List.prod_cons]

theorem guardWord_length (den : Unit → P) (t : Unit × P →₀ ℕ) :
    (guardWord den t).length = t.degree + 1 := by
  have len (l : List (Unit × P)) :
      (l.flatMap (fun i => List.replicate (t i) i)).length = (l.map t).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [ih]
  rw [guardWord,List.length_cons,len,Finset.sum_map_toList]
  rfl

theorem guardExpandBase (den : Unit → P) (p : Unit → P → F) (Q : MvPolynomial (Unit × P) K) :
    entry77Expand Q.support (fun t => algebraMap K F (Q.coeff t)) (guardWord den)
      (guardPure den p) =
    if ∀ t, p t (den t) ≠ 0 then orbitBaseJet den p Q else 0 := by
  split
  · rename_i h
    unfold orbitBaseJet
    conv_rhs => rw [Q.as_sum,map_sum]
    unfold entry77Expand
    refine Finset.sum_congr rfl ?_
    intro t _
    rw [guardWord,List.map_cons,List.prod_cons,guardWord_prod,Finset.prod_map_toList]
    simp [guardPure,h (),MvPolynomial.eval₂_monomial,Finsupp.prod]
  · rename_i h
    have hz : p () (den ()) = 0 := by
      by_contra hn
      exact h (fun | () => hn)
    simp [entry77Expand,guardWord,guardPure,hz]

theorem guardExpandJet [Fintype P] {d : ℕ} {U : Type} (den : Unit → P)
    (W : Fin d → Unit × P → MvPolynomial (Unit × P) K)
    (q : U → MvPolynomial (Unit × P) K) (p : Unit → P → F) (u : U) (j : Fin d → ℕ) :
    entry77Expand (mixedJetPoly W q u j).support
      (fun t => algebraMap K F ((mixedJetPoly W q u j).coeff t))
      (guardWord den) (guardPure den p) = jetAtPoint den W q p u j :=
  guardExpandBase den p _

#print axioms guardExpandJet
end
end Q484.Height
