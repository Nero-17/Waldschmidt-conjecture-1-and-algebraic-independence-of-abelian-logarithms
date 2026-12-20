import Q484.HeightFull.TwistReceivingLabels
import Q484.Height.ColumnProduct
import Q484.Height.PureRepresentation

namespace Q484.Height
open Q484.Crystal Q484.Upper
noncomputable section
variable {I : Type} [LinearOrder I] {N : ℕ}

def markedRecenter (d : TorsionCoords I N) :
    MOneCoords I (ZMod N) ≃ₗ[ZMod N] MOneCoords I (ZMod N) where
  toFun x := (x.1,x.2 - x.1 • d)
  invFun x := (x.1,x.2 + x.1 • d)
  left_inv x := Prod.ext rfl (sub_add_cancel _ _)
  right_inv x := Prod.ext rfl (add_sub_cancel_right _ _)
  map_add' x y := by
    refine Prod.ext rfl ?_
    change x.2 + y.2 - (x.1 + y.1) • d = x.2 - x.1 • d + (y.2 - y.1 • d)
    rw [add_smul]
    abel
  map_smul' a x := by
    refine Prod.ext rfl ?_
    change a • x.2 - (a * x.1) • d = a • (x.2 - x.1 • d)
    rw [mul_smul,smul_sub]

def columnRecenter (d : TorsionCoords I N) : CoordinateAut (Col I (PairIndex I)) N :=
  (columnSplit I N).trans (((markedRecenter d).prodCongr
    (LinearEquiv.refl (ZMod N) (PureCopies (ZMod N)))).trans (columnSplit I N).symm)

theorem columnRecenter_split (d : TorsionCoords I N) (x : Col I (PairIndex I) → ZMod N) :
    columnSplit I N (columnRecenter d x) =
      (markedRecenter d (columnSplit I N x).1,(columnSplit I N x).2) :=
  (columnSplit I N).apply_symm_apply _

theorem columnRecenter_scalar (d : TorsionCoords I N) (x : Col I (PairIndex I) → ZMod N) :
    columnRecenter d x .scalar = x .scalar := rfl

theorem columnRecenter_log (d : TorsionCoords I N) (x : Col I (PairIndex I) → ZMod N) (i : I) :
    (columnRecenter d x (.log i 0),columnRecenter d x (.log i 1)) =
      (x (.log i 0),x (.log i 1)) + x .scalar • d.1 i := by
  change (-(-x (.log i 0) - x .scalar • (d.1 i).1),-(-x (.log i 1) - x .scalar • (d.1 i).2)) =
    (x (.log i 0) + x .scalar • (d.1 i).1,x (.log i 1) + x .scalar • (d.1 i).2)
  simp only [neg_sub,sub_neg_eq_add,add_comm]

theorem columnRecenter_center (d : TorsionCoords I N) (x : Col I (PairIndex I) → ZMod N)
    (j : PairIndex I) :
    columnRecenter d x (.center j) = x (.center j) + x .scalar * d.2 j := by
  change -(-x (.center j) - x .scalar * d.2 j) = _
  rw [neg_sub,sub_neg_eq_add,add_comm]

variable {E Y Γ : Type} [AddCommGroup E] [AddCommGroup Y] [Group Γ]
    [DistribMulAction Γ E] [DistribMulAction Γ Y] (N : ℕ) [NeZero N]
    (P Q₀ Q : E) (h₀ : N • Q₀ = P) (h : N • Q = P) (fixed : ∀ g : Γ, g • P = P)
    (b : killedBy N E ≃+ TorsionCoords I N)
    (β : killedBy N Y ≃+ ZMod N × ZMod N)

def recenterVector : TorsionCoords I N :=
  b ⟨Q-Q₀,by change N • (Q-Q₀) = 0; rw [smul_sub,h,h₀,sub_self]⟩

theorem columnLinear_recenter (g : Γ) (x : MOneCoords I (ZMod N)) :
    let S := markedRecenter (recenterVector N P Q₀ Q h₀ h b)
    S (columnLinear N P Q₀ h₀ fixed b g x) = columnLinear N P Q h fixed b g (S x) := by
  intro S
  let B := columnBasis N P Q₀ h₀ b
  let B' := columnBasis N P Q h b
  have eq (y) : B' y = S (B y) := columnBasis_recenter N P Q₀ Q h₀ h b y
  obtain ⟨y,rfl⟩ := B.surjective x
  change S (B (markedTranslate N P fixed g (B.symm (B y)))) =
    B' (markedTranslate N P fixed g (B'.symm (S (B y))))
  rw [← eq y,B.symm_apply_apply,B'.symm_apply_apply,eq]

theorem columnProduct_recenter (g : Γ) (x : Col I (PairIndex I) → ZMod N) :
    let S := columnRecenter (recenterVector N P Q₀ Q h₀ h b)
    S (columnProduct (columnLinear N P Q₀ h₀ fixed b) (pureRepresentation N β) g x) =
      columnProduct (columnLinear N P Q h fixed b) (pureRepresentation N β) g (S x) := by
  dsimp only
  apply (columnSplit I N).injective
  rw [columnRecenter_split,columnProduct_split,columnProduct_split,columnRecenter_split]
  exact Prod.ext (columnLinear_recenter N P Q₀ Q h₀ h fixed b g _) rfl

end
end Q484.Height
