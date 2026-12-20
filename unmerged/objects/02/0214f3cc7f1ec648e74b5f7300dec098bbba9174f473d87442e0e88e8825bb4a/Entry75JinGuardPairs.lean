import Q484.JointCrystal.Entry75JinGuardCoords
import Q484.Tensor.LocalPath

namespace Q484.Height.MarkedProjection
open Q484.Tensor MvPolynomial
open scoped Classical
variable {I F V L : Type} {J : I → Type} [Field F] [NormedField L]

def guardWeight (J : I → Type) : Unit × P J → ℕ
  | (_,some (.inr (.inl (_,r)))) => ![3,3,6] r
  | _ => 0

theorem guardWeight_le (J : I → Type) (k : Unit × P J) : guardWeight J k ≤ 6 := by
  rcases k with ⟨_,_ | (_ | (⟨i,r⟩ | f))⟩
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · fin_cases r <;> norm_num [guardWeight]
  · exact Nat.zero_le _

theorem GuardCoords.toLocalPair (a : GuardCoords J (MvPolynomial V F))
    (ok : Prop) (v : Values (F:=F) J) (c : Unit × P J → F) (hc : c ((),none) = 1)
    (g : F →+* L) (pt : V → L) (δ : ℝ) (hd : 0 ≤ δ)
    (h : let R := fun k z Q => localPair 1 δ (g (c k * z)) (eval pt (MvPolynomial.map g Q))
         ok → R (x₀ J) v.X a.X ∧ (∀ i, R (b J i) (v.B i) (a.B i)) ∧
         (∀ i, R (w J i) (v.W i) (a.W i)) ∧ (∀ i, R (w' J i) (v.W' i) (a.W' i)) ∧
         (∀ i j, R (MarkedProjection.inv J i j) (v.W i - v.U i j)⁻¹ (a.inv i j)) ∧
         (∀ i j, R (y J i j) (v.Y i j) (a.Y i j)) ∧
         ∀ i j, R (yinv J i j) (v.Y i j)⁻¹ (a.Yinv i j)) :
    ∀ k, localPair 1 δ (g (c k * guardPure (denom J) (point ok v) k))
      (eval pt (MvPolynomial.map g (a.approx ok k))) := by
  rintro ⟨⟨⟩,k⟩
  by_cases e : ok
  · obtain ⟨hx,hb,hw,hw',hi,hy,hy'⟩ := h e
    cases k with
    | none => simp [approx,guardPure,denom,point,e,hc,localPair,hd]
    | some k =>
      simp only [approx,guardPure,denom,point,if_pos e,div_one,Option.elim]
      rcases k with (⟨⟩ | (⟨i,l⟩ | ⟨⟨i,j⟩,l⟩))
      · exact hx
      · fin_cases l
        · exact hb i
        · exact hw i
        · exact hw' i
      · fin_cases l
        · exact hi i j
        · exact hy i j
        · exact hy' i j
  · cases k <;> simp [approx,guardPure,denom,point,e,localPair,hd]

#print axioms GuardCoords.toLocalPair
end Q484.Height.MarkedProjection
