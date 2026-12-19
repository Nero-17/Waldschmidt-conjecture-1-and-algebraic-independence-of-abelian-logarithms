import Q484.HeightFull.MarkedProjection
namespace Q484.Katz
open Q484.Height MvPolynomial
noncomputable section
abbrev Entry77Vars := Unit × MarkedProjection.P (fun _ : Option Unit × Fin 2 => Empty)
abbrev Entry77FixedVars := Option (Unit ⊕ (Fin 2 × Fin 3))

def entry77SplitEquiv : Entry77FixedVars ⊕ (Fin 2 × Fin 3) ≃ Entry77Vars where
  toFun
    | .inl none => ((),none)
    | .inl (some (.inl u)) => ((),some (.inl u))
    | .inl (some (.inr (i,j))) => ((),some (.inr (.inl ((none,i),j))))
    | .inr (i,j) => ((),some (.inr (.inl ((some (),i),j))))
  invFun
    | (_,none) => .inl none
    | (_,some (.inl u)) => .inl (some (.inl u))
    | (_,some (.inr (.inl ((none,i),j)))) => .inl (some (.inr (i,j)))
    | (_,some (.inr (.inl ((some _,i),j)))) => .inr (i,j)
    | (_,some (.inr (.inr (⟨_,a⟩,_)))) => Empty.elim a
  left_inv := by
    rintro (x|z)
    · rcases x with _|(_|⟨i,j⟩) <;> rfl
    · rfl
  right_inv := by
    rintro ⟨_,_|(_|⟨⟨_|_,i⟩,j⟩|⟨⟨_,a⟩,_⟩)⟩ <;> first | rfl | exact Empty.elim a

variable {F R : Type} [CommSemiring F] [CommSemiring R]

def entry77FixedPoint (x : Entry77Vars → R) (i : Entry77FixedVars) := x (entry77SplitEquiv (.inl i))
def entry77MovingPoint (x : Entry77Vars → R) (i : Fin 2 × Fin 3) := x (entry77SplitEquiv (.inr i))

def entry77Fixed (q : MvPolynomial Entry77Vars F) (m : Entry77Vars →₀ ℕ) :
    MvPolynomial Entry77FixedVars F :=
  monomial (Finsupp.equivFunOnFinite.symm (entry77FixedPoint m)) (q.coeff m)

def entry77Moving (m : Entry77Vars →₀ ℕ) : MvPolynomial (Fin 2 × Fin 3) F :=
  monomial (Finsupp.equivFunOnFinite.symm (entry77MovingPoint m)) (1 : F)

theorem entry77SplitEval (q : MvPolynomial Entry77Vars F) (φ : F →+* R) (x : Entry77Vars → R) :
    eval₂Hom φ x q = ∑ m ∈ q.support,
      eval₂Hom φ (entry77FixedPoint x) (entry77Fixed q m) *
      eval₂Hom φ (entry77MovingPoint x) (entry77Moving (F:=F) m) := by
  classical
  conv_lhs => rw [q.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold entry77Fixed entry77Moving
  rw [eval₂Hom_monomial, eval₂Hom_monomial, eval₂Hom_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), ← Equiv.prod_comp entry77SplitEquiv,
    Fintype.prod_sum_type, mul_assoc]
  rfl

theorem entry77SplitAeval [Algebra F R] (q : MvPolynomial Entry77Vars F) (x : Entry77Vars → R) :
    aeval x q = ∑ m ∈ q.support,
      aeval (entry77FixedPoint x) (entry77Fixed q m) *
      aeval (entry77MovingPoint x) (entry77Moving (F:=F) m) :=
  entry77SplitEval q (algebraMap F R) x

#print axioms entry77SplitEval
#print axioms entry77SplitAeval
end
end Q484.Katz
