import Q484.CrystalFull.TransportShiftInvariant
import Q484.CrystalFull.TransportShiftDual

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra ℚ S]
    {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]

set_option maxHeartbeats 2400000 in
theorem transportShift_connection (E : WeierstrassCurve.Affine R) [E.IsElliptic]
    (hu : ¬ IsUnit (p:R)) (d : Derivation ℤ_[p] R R) (f : R →+* S)
    {T : Type*} [CommRing T] [Algebra T S] (D : Derivation T S S)
    (comm : ∀ x, f (d x) = D (f x))
    (c A B h₂ h₄ h₆ : S) (hc : 12*c = f E.b₂) (ha : 12*A = f E.c₄)
    (hb : 216*B = f E.c₆) (e₂ : 2*h₂ = 1) (e₄ : 4*h₄ = 1) (e₆ : 6*h₆ = 1) :
    (A^3-27*B^2) • (traceCompleteConnection E hu d).map f =
      jetShiftForm c A B h₂ h₄ h₆ (D c) (D A) (D B) := by
  obtain ⟨x,y,U,V,U',V',α,β,h,hx,hy,hu₀,hv₀,hu₁,hv₁,_,_,hh,da,db,mat⟩ :=
    transport_short_connection E hu d f
  let z := (traceDualMap f).comp (algebraMap R (DualNumber R))
  let w := (traceDualMap f).comp (splitGraph d)
  have hw (a : R) : w a = splitGraph D (f a) := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact comm a
  obtain ⟨a₀,b₀,c₀⟩ := transportShift_invariant_map E f (algebraMap S (DualNumber S)) z
    (fun a => trace_dual_map_inl f a) c A B hc ha hb
  obtain ⟨a₁,b₁,c₁⟩ := transportShift_invariant_map E f (splitGraph D) w hw c A B hc ha hb
  obtain ⟨ex,eu,ev⟩ := transportShift_invariant (E.map z) x U V _ _ _ hx hu₀ hv₀ a₀ b₀ c₀
  obtain ⟨ey,eu',ev'⟩ := transportShift_invariant (E.map w) y U' V' _ _ _ hy hu₁ hv₁ a₁ b₁ c₁
  rw [eu] at hh
  rw [eu',eu,ev] at da
  rw [ev',ev,eu] at db
  have hm (M : Matrix (Fin 2) (Fin 2) R) :
      (traceTransportDual 1 M).map (traceDualMap f) = traceTransportDual 1 (M.map f) := by
    ext i j : 1
    apply TrivSqZeroExt.ext
    · change f ((1 : Matrix (Fin 2) (Fin 2) R) i j) = (1 : Matrix (Fin 2) (Fin 2) S) i j
      simp [Matrix.one_apply,apply_ite f]
    · rfl
  rw [ey,ex,hm] at mat
  exact transportShift_dual c A B (D c) (D A) (D B) h₂ h₄ h₆ e₂ e₄ e₆ α β h _ hh da db mat

end Q484.CrystalFull
