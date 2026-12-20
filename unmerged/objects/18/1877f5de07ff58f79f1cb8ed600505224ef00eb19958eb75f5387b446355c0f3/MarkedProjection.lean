import Mathlib
namespace Q484.Height.MarkedProjection
open scoped Classical
variable {I : Type} (K : I → Type)

abbrev Index := Unit ⊕ (I × Fin 3) ⊕ ((Σ i, K i) × Fin 3)
abbrev P := Option (Index K)
def denom : Unit → P K := fun _ => none
def x₀ : Unit × P K := ((),some (.inl ()))
def b (i : I) : Unit × P K := ((),some (.inr (.inl (i,0))))
def w (i : I) : Unit × P K := ((),some (.inr (.inl (i,1))))
def w' (i : I) : Unit × P K := ((),some (.inr (.inl (i,2))))
def inv (i : I) (j : K i) : Unit × P K := ((),some (.inr (.inr (⟨i,j⟩,0))))
def y (i : I) (j : K i) : Unit × P K := ((),some (.inr (.inr (⟨i,j⟩,1))))
def yinv (i : I) (j : K i) : Unit × P K := ((),some (.inr (.inr (⟨i,j⟩,2))))

variable {F : Type} [Field F]
structure Values where
  X : F
  B : I → F
  W : I → F
  W' : I → F
  U : ∀ i, K i → F
  Y : ∀ i, K i → F

variable {K}
def coord (a : Values (F := F) K) : Index K → F
  | .inl _ => a.X
  | .inr (.inl (i,l)) => ![a.B i, a.W i, a.W' i] l
  | .inr (.inr (⟨i,j⟩,l)) => ![(a.W i - a.U i j)⁻¹,a.Y i j,(a.Y i j)⁻¹] l

noncomputable def point (ok : Prop) (a : Values (F := F) K) (_ : Unit) : P K → F
  | none => if ok then 1 else 0
  | some i => if ok then coord a i else 1

theorem nonzero (ok : Prop) (a : Values (F := F) K) (t : Unit) :
    ∃ j, point ok a t j ≠ 0 := by
  by_cases h : ok
  · exact ⟨none, by simp [point,h]⟩
  · exact ⟨some (.inl ()),by simp [point,h]⟩

theorem valid (ok : Prop) (a : Values (F := F) K) :
    (∀ t, point ok a t (denom K t) ≠ 0) ↔ ok := by
  by_cases h : ok <;> simp [denom,point,h]

def ratio (v : Unit → P K → F) (j : Unit × P K) :=
  v j.1 j.2 / v j.1 (denom K j.1)

theorem generators {ok : Prop} (a : Values (F := F) K)
    (h : ∀ t, point ok a t (denom K t) ≠ 0) :
    let v := ratio (point ok a)
    v (x₀ K) = a.X ∧ (∀ i, v (b K i) = a.B i) ∧
    (∀ i, v (w K i) = a.W i) ∧ (∀ i, v (w' K i) = a.W' i) ∧
    (∀ i j, v (inv K i j) = (a.W i - a.U i j)⁻¹) ∧
    (∀ i j, v (y K i j) = a.Y i j) ∧ (∀ i j, v (yinv K i j) = (a.Y i j)⁻¹) := by
  have ho := (valid ok a).mp h
  simp [ratio,x₀,b,w,w',inv,y,yinv,point,coord,denom,ho]

variable {L : Type} [Field L] [Algebra L F]
theorem equivariant (g : F ≃ₐ[L] F) {ok ok' : Prop} (a a' : Values (F := F) K)
    (ho : ok ↔ ok') (hx : ok → g a.X = a'.X)
    (hb : ∀ i, ok → g (a.B i) = a'.B i) (hw : ∀ i, ok → g (a.W i) = a'.W i)
    (hw' : ∀ i, ok → g (a.W' i) = a'.W' i)
    (hu : ∀ i j, ok → g (a.U i j) = a'.U i j)
    (hy : ∀ i j, ok → g (a.Y i j) = a'.Y i j) (t : Unit) :
    ∃ v : Fˣ, ∀ j, g (point ok a t j) = (v : F) * point ok' a' t j := by
  refine ⟨1,?_⟩
  intro j
  by_cases h : ok
  · have h' := ho.mp h
    rcases j with _|(_|⟨i,l⟩|⟨⟨i,j⟩,l⟩)
    · simp [point,h,h']
    · simp [point,h,h',coord,hx h]
    · fin_cases l <;> simp [point,h,h',coord,hb i h,hw i h,hw' i h]
    · fin_cases l <;> simp [point,h,h',coord,hw i h,hu i j h,hy i j h]
  · cases j <;> simp [point,h,mt ho.mpr h]

end Q484.Height.MarkedProjection
