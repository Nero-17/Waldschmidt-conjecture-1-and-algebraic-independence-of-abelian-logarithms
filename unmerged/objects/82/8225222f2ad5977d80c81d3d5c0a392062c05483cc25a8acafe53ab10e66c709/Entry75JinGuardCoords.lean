import Q484.SignedDirection.UnifiedGuardExpand
import Q484.HeightFull.MarkedProjection

namespace Q484.Height.MarkedProjection
open scoped Classical
noncomputable section
variable {I F A : Type} {J : I → Type} [Field F] [Zero A] [One A]

structure GuardCoords (J : I → Type) (A : Type) where
  X : A
  B : I → A
  W : I → A
  W' : I → A
  inv : ∀ i, J i → A
  Y : ∀ i, J i → A
  Yinv : ∀ i, J i → A

def GuardCoords.atom (a : GuardCoords J A) : Index J → A
  | .inl _ => a.X
  | .inr (.inl (i,l)) => ![a.B i, a.W i, a.W' i] l
  | .inr (.inr (⟨i,j⟩,l)) => ![a.inv i j, a.Y i j, a.Yinv i j] l

def GuardCoords.approx (a : GuardCoords J A) (ok : Prop) (k : Unit × P J) : A :=
  if ok then k.2.elim 1 a.atom else 0

theorem GuardCoords.transfer (a : GuardCoords J A) (ok : Prop) (v : Values (F:=F) J)
    (R : A → F → Prop) (hz : R 0 0) (ho : R 1 1)
    (h : ok → R a.X v.X ∧ (∀ i, R (a.B i) (v.B i)) ∧ (∀ i, R (a.W i) (v.W i)) ∧
      (∀ i, R (a.W' i) (v.W' i)) ∧ (∀ i j, R (a.inv i j) (v.W i - v.U i j)⁻¹) ∧
      (∀ i j, R (a.Y i j) (v.Y i j)) ∧ ∀ i j, R (a.Yinv i j) (v.Y i j)⁻¹) :
    ∀ k, R (a.approx ok k) (guardPure (denom J) (point ok v) k) := by
  rintro ⟨_,k⟩
  by_cases e : ok
  · obtain ⟨hx,hb,hw,hw',hi,hy,hy'⟩ := h e
    cases k with
    | none => simpa [approx,guardPure,denom,point,e] using ho
    | some k =>
      simp only [approx,guardPure,denom,point,if_pos e,div_one,Option.elim]
      rcases k with (_ | (⟨i,l⟩ | ⟨⟨i,j⟩,l⟩))
      · exact hx
      · fin_cases l
        · exact hb i
        · exact hw i
        · exact hw' i
      · fin_cases l
        · exact hi i j
        · exact hy i j
        · exact hy' i j
  · cases k <;> simpa [approx,guardPure,denom,point,e] using hz

#print axioms GuardCoords.transfer
end
end Q484.Height.MarkedProjection
