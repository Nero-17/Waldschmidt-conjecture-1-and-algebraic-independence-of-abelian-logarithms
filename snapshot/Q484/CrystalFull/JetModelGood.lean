import Q484.CrystalFull.JetModelFive
import Q484.CrystalFull.JetModelUniversal

namespace Q484.CrystalFull
open WeierstrassCurve
variable {R S K : Type*} [CommRing R] [CommRing S] [NormedField K] [IsUltrametricDist K]

def jetModelCloseRing (i : R →+* K) (hi : ∀ x, ‖i x‖ ≤ 1)
    (f : S →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) : Subring (R × S) where
  carrier := {x | ‖i x.1 - f x.2‖ < 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by
    intro x hx
    change ‖i (-x.1) - f (-x.2)‖ < 1
    rw [map_neg,map_neg,neg_sub_neg,norm_sub_rev]
    exact hx
  add_mem' := by
    intro x y hx hy
    change ‖i (x.1+y.1) - f (x.2+y.2)‖ < 1
    rw [map_add,map_add,add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  mul_mem' := by
    intro x y hx hy
    change ‖i (x.1*y.1) - f (x.2*y.2)‖ < 1
    rw [map_mul,map_mul,show i x.1*i y.1 - f x.2*f y.2 =
      i x.1*(i y.1-f y.2) + (i x.1-f x.2)*f y.2 by ring]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    rw [norm_mul,norm_mul]
    exact max_lt ((mul_le_of_le_one_left (norm_nonneg _) (hi _)).trans_lt hy)
      ((mul_le_of_le_one_right (norm_nonneg _) (hf _)).trans_lt hx)

theorem jetModelFive_delta_close (i : R →+* K) (hi : ∀ x, ‖i x‖ ≤ 1)
    (f : S →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (L : WeierstrassCurve S)
    (c d : Fin 5 → R) (close : ∀ k, ‖i (c k)-f (jetModelCoeffs L k)‖ < 1) :
    ‖i ((jetModelFive c d).map (Polynomial.evalRingHom 0)).Δ - f L.Δ‖ < 1 := by
  let T := jetModelCloseRing i hi f hf
  let a : Fin 5 → T := fun k => ⟨(c k,jetModelCoeffs L k),close k⟩
  let J : WeierstrassCurve T := ⟨a 0,a 1,a 2,a 3,a 4⟩
  let g := (RingHom.fst R S).comp T.subtype
  let h := (RingHom.snd R S).comp T.subtype
  have eg : J.map g = (jetModelFive c d).map (Polynomial.evalRingHom 0) := by
    rw [jetModelFive_center]
    rfl
  have eh : J.map h = L := by ext1 <;> rfl
  rw [← eg,← eh,map_Δ,map_Δ]
  exact J.Δ.property

theorem jetModelFive_good (i : R →+* K) (hi : ∀ x, ‖i x‖ ≤ 1)
    (f : S →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (localUnit : ∀ x, ‖f x‖ = 1 → IsUnit x)
    (L : WeierstrassCurve S) (c d : Fin 5 → R)
    [((jetModelFive c d).map (Polynomial.evalRingHom 0)).IsElliptic]
    (close : ∀ k, ‖i (c k)-f (jetModelCoeffs L k)‖ < 1) : L.IsElliptic := by
  let J := (jetModelFive c d).map (Polynomial.evalRingHom 0)
  have hd : ‖i J.Δ - f L.Δ‖ < 1 := jetModelFive_delta_close i hi f hf L c d close
  have he : 1 ≤ ‖i J.Δ‖ := by
    obtain ⟨y,hy⟩ := J.isUnit_Δ.exists_right_inv
    have h := mul_le_of_le_one_right (norm_nonneg (i J.Δ)) (hi y)
    rw [← norm_mul,← map_mul,hy,map_one,norm_one] at h
    exact h
  constructor
  apply localUnit
  refine le_antisymm (hf _) ?_
  have h := IsUltrametricDist.norm_add_le_max (i J.Δ - f L.Δ) (f L.Δ)
  rw [sub_add_cancel] at h
  exact (le_max_iff.mp (he.trans h)).resolve_left (not_le.mpr hd)

end Q484.CrystalFull
