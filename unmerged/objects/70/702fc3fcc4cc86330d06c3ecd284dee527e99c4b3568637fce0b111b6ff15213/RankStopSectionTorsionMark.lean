import Q484.HeightFull.RankStopSectionTorsionActual
namespace Q484.Height
open ComplexFactor MarkedProjection
variable {I U H A C : Type} [LinearOrder I] [AddCommGroup U] [AddCommGroup H]
  [AddCommGroup A] [AddCommGroup C]
set_option maxHeartbeats 1200000

theorem rankStopSectionTorsionMark {N : ℕ} [NeZero N]
    (ι : A →+ C) (u : ℂ →+ C) (Λ : ℤ × ℤ →+ ℂ)
    (exactness : ∀ z, u z = 0 ↔ ∃ v, Λ v = z)
    (φ : H →+ A) (π : I → U →+ H) (mark : ∀ i : I, upperMarks i → H)
    (β : killedBy N H ≃+ ZMod N × ZMod N)
    (hβ : ∀ v : ℤ × ℤ, ι (φ (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) = u (Λ v / N))
    (q : ∀ i, upperMarks i → ℂ) (hp : ∀ i j, ι (φ (mark i j)) = u (q i j))
    (log : A → ℂ) (law : ∀ x, u (log x) = ι x)
    (Q : U) (hQ : ∀ i j, N • π j.val Q = mark i j) :
    ∃ a : ∀ i, upperMarks i → A, ∀ i j, ι (a i j) = u (q i j / N) := by
  have single (i : I) (j : upperMarks i) : ∃ a : A, ι a = u (q i j / N) := by
    let b := φ (π j.val Q)
    have h : u (q i j - N • log b) = 0 := by
      rw [map_sub,map_nsmul,law,← map_nsmul]
      unfold b
      rw [← map_nsmul,hQ i j,hp,sub_self]
    obtain ⟨v,hv⟩ := (exactness _).mp h
    refine ⟨b + φ (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val,?_⟩
    rw [map_add,hβ,hv,← law,← map_add,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _
      (Nat.cast_ne_zero.mpr (NeZero.ne N)),add_sub_cancel]
  choose a ha using single
  exact ⟨a,ha⟩
#print axioms rankStopSectionTorsionMark
end Q484.Height
