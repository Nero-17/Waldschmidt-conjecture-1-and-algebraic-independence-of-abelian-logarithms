import Q484.MovingCompare.OrbitLetters

namespace Q484.MovingCompare
noncomputable section
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s : ℕ}
    {X Y Ξ : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {x : ℝ}
    {Z : Ξ → Matrix X X K} {digits : Fin (m*s) × Bool → ℤ → List Ξ}

def OrbitLetters.reindex (v : OrbitLetters τ g x Z digits) (e : Y ≃ X) :
    OrbitLetters τ g x (fun a => (Z a).submatrix e e) digits := by
  refine { v with
    core := fun a => (v.core a).submatrix e e
    error := fun a => (v.error a).submatrix e e
    ε := fun a => (v.ε a).submatrix e e
    i := v.i.submatrix id e
    p := v.p.submatrix e id
    hip := ?_
    split := ?_
    grid := ?_
    hU := fun i j => v.hU i (e j)
    hV := fun i j => v.hV (e i) j }
  · change v.p.submatrix e (Equiv.refl _) * v.i.submatrix (Equiv.refl _) e = 1
    rw [Matrix.submatrix_mul_equiv, v.hip, Matrix.submatrix_one_equiv]
  · intro t z hz a ha
    obtain ⟨h, hb⟩ := v.split t z hz a ha
    exact ⟨congrArg (fun M => M.submatrix e e) h, fun i j => hb (e i) (e j)⟩
  · intro t z hz a ha
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    exact v.grid t z hz a ha

theorem OrbitLetters.reindex_error_rank (v : OrbitLetters τ g x Z digits) (e : Y ≃ X)
    (a : Ξ) : ((v.reindex e).error a).rank = (v.error a).rank := by
  change ((v.error a).submatrix e e).rank = _
  rw [Matrix.rank_submatrix]

theorem OrbitLetters.exists_reindex (v : OrbitLetters τ g x Z digits) (e : Y ≃ X)
    {Z' : Ξ → Matrix Y Y K} (hz : ∀ a, Z' a = (Z a).submatrix e e) :
    ∃ w : OrbitLetters τ g x Z' digits,
      w.U = v.U ∧ w.V = v.V ∧ w.cost = v.cost ∧
      (∀ a, (w.error a).rank = (v.error a).rank) ∧
      Fintype.card w.A = Fintype.card v.A ∧ Fintype.card w.I = Fintype.card v.I ∧
      Fintype.card w.H = Fintype.card v.H ∧ w.digitSize = v.digitSize ∧
      w.digitError = v.digitError ∧ w.matrixSize = v.matrixSize := by
  have he : Z' = fun a => (Z a).submatrix e e := funext hz
  subst Z'
  exact ⟨v.reindex e, rfl, rfl, rfl, v.reindex_error_rank e, rfl, rfl, rfl, rfl, rfl, rfl⟩

end
end Q484.MovingCompare
