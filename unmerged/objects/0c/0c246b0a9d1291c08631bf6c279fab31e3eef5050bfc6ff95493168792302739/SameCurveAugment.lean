import Q484.Height.MarkTensor
import Q484.Height.PureRepresentation

namespace Q484.Height
open Q484.Crystal Q484.Readout Matrix MvPolynomial
noncomputable section
variable {I J : Type}

abbrev SingleCol (I J : Type) := Unit ⊕ MarkIndex I J ⊕ (Fin 2 × Fin 2)

def collapseCol : Col I J → SingleCol I J
  | .scalar => .inl ()
  | .log i a => .inr (.inl (.inl (i,a)))
  | .center j => .inr (.inl (.inr j))
  | .moving i j | .fixed i j => .inr (.inr (i,j))

def selectCol : SingleCol I J → Col I J
  | .inl _ => .scalar
  | .inr (.inl (.inl (i,a))) => .log i a
  | .inr (.inl (.inr j)) => .center j
  | .inr (.inr (i,j)) => .fixed i j

theorem collapse_select (i : SingleCol I J) : collapseCol (selectCol i) = i := by
  rcases i with (_ | ((⟨i,a⟩ | j) | ⟨i,j⟩)) <;> rfl

def diagonalTensor (R : Type) [CommRing R] (k : ℕ) :
    ((Fin k → SingleCol I J) → R) →ₗ[R] ((Fin k → Col I J) → R) where
  toFun f w := f (collapseCol ∘ w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def selectTensor (R : Type) [CommRing R] (k : ℕ) :
    ((Fin k → Col I J) → R) →ₗ[R] ((Fin k → SingleCol I J) → R) where
  toFun f w := f (selectCol ∘ w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem select_diagonalTensor (R : Type) [CommRing R] (k : ℕ)
    (f : (Fin k → SingleCol I J) → R) :
    selectTensor R k (diagonalTensor R k f) = f := by
  funext w
  exact congrArg f (funext fun i => collapse_select (w i))

theorem diagonalTensor_pure (k : ℕ) (v : SingleCol I J → ℂ) :
    diagonalTensor ℂ k (pureCoordinates k v) = pureCoordinates k (v ∘ collapseCol) := rfl

theorem markAct_diagonal (row col : J → I) (e n : ℂ) (u : I → ℂ × ℂ) (c : J → ℂ)
    (v : SingleCol I J → ℂ) :
    let y := markAct row col e n u c (v ∘ collapseCol)
    (y ∘ selectCol) ∘ collapseCol = y := by
  intro y
  funext i
  cases i <;> rfl

theorem sameCurve_pure_action {E Γ : Type} [AddCommGroup E] [Group Γ] [DistribMulAction Γ E]
    (N : ℕ) (β : killedBy N E ≃+ ZMod N × ZMod N) (g : Γ)
    (M : Matrix (Fin 2) (Fin 2) (ZMod N)) :
    pureRepresentation N β g (M,M) = (pureBlock N β g M,pureBlock N β g M) := rfl

variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem sameCurve_marked_orbit (k : ℕ) (row col : J → I) (e n : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (hn : n ≠ 0) (hU : U.det ≠ 0) (m : MarkIndex I J → ℂ) :
    ∃ u c, let y := markNormalized row col e n U v z 0 0
      tensorAction k (markMatrix row col e n u c)
        (diagonalTensor ℂ k (pureCoordinates k (y ∘ selectCol))) =
      diagonalTensor ℂ k (pureCoordinates k (rawFrame U 1 m ∘ selectCol)) := by
  obtain ⟨u,c,h⟩ := markOrbit_frame row col e n U v z hn hU m
  refine ⟨u,c,?_⟩
  intro y
  have hy (u c) : (markNormalized row col e n U v z u c ∘ selectCol) ∘ collapseCol =
      markNormalized row col e n U v z u c := by funext i; cases i <;> rfl
  rw [diagonalTensor_pure,diagonalTensor_pure,← h,hy,show (y ∘ selectCol) ∘ collapseCol = y from hy 0 0,
    tensorAction_pure,markMatrix_apply row col e n U v z hn]

#print axioms sameCurve_marked_orbit
#print axioms select_diagonalTensor
end
end Q484.Height
