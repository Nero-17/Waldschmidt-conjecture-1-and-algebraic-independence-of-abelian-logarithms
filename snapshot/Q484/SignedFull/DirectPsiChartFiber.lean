import Q484.SignedFull.DirectPsiChart

namespace Q484.Signed.Direct
open Q484.Height.MarkedProjection
noncomputable section
variable {I J : Type} (row col : J → I)

abbrev psiChartFiber (a : PsiAxis I) := {j : J // Sum.inl (row j) = a}

def psiChartFiberEquiv : Sigma (psiChartFiber row) ≃ J where
  toFun x := x.2.val
  invFun j := ⟨.inl (row j), ⟨j,rfl⟩⟩
  left_inv := by
    rintro ⟨a,⟨j,h⟩⟩
    subst a
    rfl
  right_inv _ := rfl

@[simp] theorem psiChartFiberEquiv_axis (j : J) :
    ((psiChartFiberEquiv row).symm j).1 = .inl (row j) := rfl

instance psiChartFiber_empty (a : Fin 2 ⊕ Fin 2) :
    IsEmpty (psiChartFiber row (.inr a)) where
  false j := Sum.inl_ne_inr j.property

def psiChartFiberCol {R : Type} (q : I → R) (a : PsiAxis I) (j : psiChartFiber row a) :=
  q (col j.val)

@[simp] theorem psiChartFiberCol_apply {R : Type} (q : I → R) (j : J) :
    psiChartFiberCol row col q ((psiChartFiberEquiv row).symm j).1
      ((psiChartFiberEquiv row).symm j).2 = q (col j) := rfl

variable (E : EllipticChart (psiChartFiber row)) (q s : I → ℂ)
    (x : ℂ) (z t : PsiAxis I → ℂ) (γ : ∀ a, psiChartFiber row a → ℂ)

theorem psiChartFiber_inv (hq : E.q = psiChartFiberCol row col q) (j : J) :
    psiChartValues (psiChartFiberEquiv row) (E.values x z t γ) (.inr j) =
      (E.X (z (.inl (row j))) - E.X (q (col j)))⁻¹ := by
  unfold psiChartValues EllipticChart.values
  rw [hq]
  rfl

def psiChartFiberY (j : J) :=
  Complex.exp (γ (.inl (row j)) ⟨j,rfl⟩) *
    (s (col j) * E.S (z (.inl (row j)) + q (col j)) /
      (E.S (z (.inl (row j))) * E.S (q (col j))) *
      Complex.exp (-(t (.inl (row j)) * q (col j))))

theorem psiChartFiber_sign (hq : E.q = psiChartFiberCol row col q)
    (hs : E.s = psiChartFiberCol row col s) (j : J) (b : Bool) :
    psiChartValues (psiChartFiberEquiv row) (E.values x z t γ) (.inl (.inr (.inr (j,b)))) =
      if b then psiChartFiberY row col E q s z t γ j
      else (psiChartFiberY row col E q s z t γ j)⁻¹ := by
  unfold psiChartValues EllipticChart.values
  rw [hq,hs]
  rfl

#print axioms psiChartFiber_inv
#print axioms psiChartFiber_sign
end
end Q484.Signed.Direct
