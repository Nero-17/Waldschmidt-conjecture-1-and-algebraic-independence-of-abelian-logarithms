import Q484.HeightFull.GridModelChange
namespace Q484.Height
open WeierstrassCurve.Affine
variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (E D : WeierstrassCurve.Affine K) [E.IsElliptic] [D.IsElliptic]
    (h1 : D.a₁ = 0) (h2 : D.a₂ = 0) (h3 : D.a₃ = 0)
    (h4 : D.a₄ = -E.c₄/48) (h6 : D.a₆ = -E.c₆/864)
set_option maxHeartbeats 2200000
noncomputable def gridModelEquiv : E.Point ≃+ D.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some _ _ ((gridModelNS E D h1 h2 h3 h4 h6 x y).mp h)
  invFun
    | .zero => .zero
    | .some x y h => .some (x-E.b₂/12) (y-(E.a₁*(x-E.b₂/12)+E.a₃)/2)
        ((gridModelNS E D h1 h2 h3 h4 h6 _ _).mpr (by simpa))
  left_inv := by
    rintro (_ | ⟨x,y,h⟩)
    · rfl
    · simp
  right_inv := by
    rintro (_ | ⟨x,y,h⟩)
    · rfl
    · simp
  map_add' := by
    rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,k⟩)
    any_goals rfl
    by_cases hn : x=u ∧ y=E.negY u v
    · have he := (gridModelOpp E D h1 h3 x y u v).mp hn
      rw [Point.add_of_Y_eq hn.1 hn.2]
      exact (Point.add_of_Y_eq he.1 he.2).symm
    · have same (hx : x=u) : y=v := by
        rcases (Point.X_eq_iff (h₁ := h) (h₂ := k)).mp hx with eq|eq
        · exact (Point.some.inj eq).2
        · rw [Point.neg_some] at eq
          exact (hn (Point.some.inj eq)).elim
      have he := mt (gridModelOpp E D h1 h3 x y u v).mpr hn
      rw [Point.add_some hn]
      dsimp only
      rw [Point.add_some he,Point.some.injEq,gridModelSlope E D h1 h2 h3 h4 x y u v same hn]
      simp only [addY,negAddY,negY,addX,h1,h2,h3,WeierstrassCurve.b₂]
      constructor <;> ring
#print axioms gridModelEquiv
end Q484.Height
