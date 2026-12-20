import Q484.HeightFull.PointFibres

namespace Q484.Height.PointBiextension
variable {A L Γ : Type} [AddCommGroup A] [Field L]
  [Group Γ] [DistribMulAction Γ A] [DistribMulAction Γ (Additive Lˣ)]
  (D : PointBiextension A L) (N : ℕ)

structure Transport (D : PointBiextension A L) (Γ : Type) [Group Γ]
    [DistribMulAction Γ A] [DistribMulAction Γ (Additive Lˣ)] where
  act : ∀ g : Γ, ∀ a, D.H a →+ D.H (g • a)
  base : ∀ g a y, D.π (g • a) (act g a y) = g • D.π a y
  scalar : ∀ g a m, act g a (D.j a m) = D.j (g • a) (g • m)
  toric : ∀ (n : ℕ) (g : Γ) (t : killedBy n A) y,
    D.toricPower n (torsionTranslate n g t) (act g t.val y) = g • D.toricPower n t y

def Ratio (t a : killedBy N A) (w : Additive Lˣ) : Prop :=
  ∃ (x : D.H t.val) (m : Additive Lˣ),
    D.π t.val x = a.val ∧ N • x = D.j t.val m ∧ D.toricPower N t x - m = w

theorem ratio_unique (t a : killedBy N A) {w w' : Additive Lˣ}
    (h : D.Ratio N t a w) (h' : D.Ratio N t a w') : w = w' := by
  obtain ⟨x,m,hx,nx,rfl⟩ := h
  obtain ⟨y,k,hy,ny,rfl⟩ := h'
  obtain ⟨z,hz⟩ := (D.ker t.val (x-y)).mp (by rw [map_sub,hx,hy,sub_self])
  have he : N • z = m-k := D.inj _ (by rw [map_nsmul,hz,smul_sub,nx,ny,map_sub])
  have ht := D.toricPower_scalar N t z
  rw [hz,map_sub,he] at ht
  rw [sub_eq_iff_eq_add.mp ht]; abel

theorem equivariant (ρ : D.Transport Γ)
    (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))
    (ratio : ∀ t a, D.Ratio N t a (e a t).val)
    (g : Γ) (v w : killedBy N A) :
    torsionTranslate N g (e v w) = e (torsionTranslate N g v) (torsionTranslate N g w) := by
  apply Subtype.ext
  apply D.ratio_unique N _ _ _ (ratio _ _)
  obtain ⟨x,m,hx,nx,h⟩ := ratio w v
  refine ⟨ρ.act g w.val x,g • m,?_,?_,?_⟩
  · exact (ρ.base _ _ _).trans (congrArg (g • ·) hx)
  · exact (map_nsmul (ρ.act g w.val) N x).symm.trans
      ((congrArg (ρ.act g w.val) nx).trans (ρ.scalar _ _ _))
  · rw [ρ.toric, ← smul_sub,h]
    rfl

end Q484.Height.PointBiextension

