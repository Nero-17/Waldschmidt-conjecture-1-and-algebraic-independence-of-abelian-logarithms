import Q484.HeightFull.MarkedProjection
namespace Q484.Height.MarkedProjection

variable {I E F L : Type} [AddCommGroup E] [Field F] [Field L] [Algebra L F]
variable {K : I → Type}

def Good (Q : I → E) (D : ∀ i, K i → E) : Prop :=
  ∀ i, Q i ≠ 0 ∧ ∀ j, Q i ≠ D i j ∧ Q i ≠ -D i j

theorem deleted (Q : I → E) (D : ∀ i, K i → E) (a : Values (F := F) K) :
    point (Good Q D) a () (denom K ()) = 0 ↔
    ∃ i, Q i = 0 ∨ ∃ j, Q i = D i j ∨ Q i = -D i j := by
  rw [show point (Good Q D) a () (denom K ()) = 0 ↔ ¬ Good Q D by
    by_cases h : Good Q D <;> simp [denom,point,h]]
  unfold Good
  push Not
  exact exists_congr fun i => imp_iff_not_or.trans (by simp [imp_iff_not_or])

theorem good_map (Q Q' : I → E) (D : ∀ i, K i → E) (g : E ≃+ E)
    (hp : ∀ i, g (Q i) = Q' i) (hd : ∀ i j, g (D i j) = D i j) :
    Good Q D ↔ Good Q' D := by
  have h0 (i : I) : Q i = 0 ↔ Q' i = 0 := by
    rw [← g.injective.eq_iff,hp,map_zero]
  have h1 (i : I) (j : K i) : Q i = D i j ↔ Q' i = D i j := by
    rw [← g.injective.eq_iff,hp,hd]
  have h2 (i : I) (j : K i) : Q i = -D i j ↔ Q' i = -D i j := by
    rw [← g.injective.eq_iff,hp,map_neg,hd]
  simp only [Good,ne_eq,h0,h1,h2]

abbrev Labels (K : I → Type) : I ⊕ (Bool × Fin 2) → Type :=
  Sum.elim K (fun _ => Empty)

def marks (D : ∀ i, K i → E) : ∀ i, Labels K i → E
  | .inl i => D i
  | .inr _ => Empty.elim

def combined (Q : I → E) (Y : Bool → Fin 2 → E) : I ⊕ (Bool × Fin 2) → E :=
  Sum.elim Q (fun p => Y p.1 p.2)

theorem combined_good (Q : I → E) (Y : Bool → Fin 2 → E) (D : ∀ i, K i → E) :
    Good (combined Q Y) (marks D) ↔ Good Q D ∧ ∀ s i, Y s i ≠ 0 := by
  constructor
  · intro h
    exact ⟨fun i => h (.inl i),fun s i => (h (.inr (s,i))).1⟩
  · rintro ⟨h,hY⟩ (i|⟨s,i⟩)
    · exact h i
    · exact ⟨hY s i,fun j => Empty.elim j⟩

variable {A Z : Type}
noncomputable def projection (Q : Z → I → E) (D : ∀ i, K i → E)
    (a : A → Z → (Bool → Fin 2 → E) → Values (F := F) (Labels K))
    (r : A) (z : Z) (Y : Bool → Fin 2 → E) :=
  point (Good (combined (Q z) Y) (marks D)) (a r z Y)

theorem projection_valid (Q : Z → I → E) (D : ∀ i, K i → E)
    (a : A → Z → (Bool → Fin 2 → E) → Values (F := F) (Labels K))
    (r : A) (z : Z) (Y : Bool → Fin 2 → E) :
    (∀ t, projection Q D a r z Y t (denom (Labels K) t) ≠ 0) ↔
      Good (Q z) D ∧ ∀ s i, Y s i ≠ 0 :=
  (valid _ _).trans (combined_good _ _ _)

def transport (g : F ≃ₐ[L] F) (a : Values (F := F) K) : Values (F := F) K :=
  ⟨g a.X,fun i => g (a.B i),fun i => g (a.W i),fun i => g (a.W' i),
    fun i j => g (a.U i j),fun i j => g (a.Y i j)⟩

theorem projection_galois [MulAction (F ≃ₐ[L] F) Z] [DistribMulAction (F ≃ₐ[L] F) E]
    (Q : Z → I → E) (D : ∀ i, K i → E)
    (a : A → Z → (Bool → Fin 2 → E) → Values (F := F) (Labels K))
    (hq : ∀ (g : F ≃ₐ[L] F) z i, g • Q z i = Q (g • z) i)
    (hd : ∀ (g : F ≃ₐ[L] F) i j, g • D i j = D i j)
    (ha : ∀ (g : F ≃ₐ[L] F) r z Y, Good (Q z) D → (∀ s i, Y s i ≠ 0) →
      transport g (a r z Y) = a r (g • z) (fun s i => g • Y s i))
    (g : F ≃ₐ[L] F) (r : A) (z : Z) (Y : Bool → Fin 2 → E) (t : Unit) :
    ∃ v : Fˣ, ∀ j, g (projection Q D a r z Y t j) =
      (v : F) * projection Q D a r (g • z) (fun s i => g • Y s i) t j := by
  have ho := good_map (Q z) (Q (g • z)) D (DistribMulAction.toAddEquiv E g) (hq g z) (hd g)
  have hg : Good (combined (Q z) Y) (marks D) ↔
      Good (combined (Q (g • z)) (fun s i => g • Y s i)) (marks D) := by
    have hzero (x : E) : g • x ≠ 0 ↔ x ≠ 0 := by
      let e := DistribMulAction.toAddEquiv E g
      change e x ≠ 0 ↔ x ≠ 0
      exact not_congr (map_eq_zero_iff e e.injective)
    simp only [combined_good,ho,hzero]
  have h (h' : Good (combined (Q z) Y) (marks D)) :=
    ha g r z Y ((combined_good _ _ _).mp h').1 ((combined_good _ _ _).mp h').2
  exact equivariant g _ _ hg (fun e => congrArg Values.X (h e))
    (fun i e => congrArg (fun v => v.B i) (h e)) (fun i e => congrArg (fun v => v.W i) (h e))
    (fun i e => congrArg (fun v => v.W' i) (h e)) (fun i j e => congrArg (fun v => v.U i j) (h e))
    (fun i j e => congrArg (fun v => v.Y i j) (h e)) t

end Q484.Height.MarkedProjection
