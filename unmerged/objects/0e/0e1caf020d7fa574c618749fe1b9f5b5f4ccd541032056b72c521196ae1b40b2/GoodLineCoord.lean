import Q484.HeightFull.GoodLineMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
namespace Q484.Height
open Q484.Geometry IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {L X Y U : Type} [Field L] [AddCommGroup X] [AddCommGroup Y]

theorem goodLineCoord (f : X →+ Y) (i : Additive Lˣ →+ X)
    (inj : Function.Injective i) (ker : ∀ x, f x = 0 ↔ ∃ m, i m = x)
    (b : U → Y) (hb : Function.Injective b) (s : U → X) (hs : ∀ u, f (s u) = b u)
    (c : L) :
    ∃ coord : X → L,
      (∀ x (t : Lˣ), coord (x + i (Additive.ofMul t)) = coord x * (t : L)) ∧
      (∀ u (m : Additive Lˣ), coord (s u + i m) = c * (m.toMul : L)) ∧
      (∀ x, (¬ ∃ u, f x = b u) → coord x = 0) ∧
      (∀ x u, f x = b u → ∃ m, x = s u + i m ∧ coord x = c * (m.toMul : L)) := by
  classical
  have hi (m) : f (i m) = 0 := (ker _).mpr ⟨m,rfl⟩
  have dec (x u) (h : f x = b u) : ∃ m, x = s u + i m := by
    obtain ⟨m,hm⟩ := (ker (x - s u)).mp (by rw [map_sub,h,hs,sub_self])
    exact ⟨m, by rw [hm,add_sub_cancel]⟩
  let coord := fun x => if h : ∃ m, ∃ u, x = s u + i m then
    c * (h.choose.toMul : L) else 0
  have val (u : U) (m : Additive Lˣ) : coord (s u + i m) = c * (m.toMul : L) := by
    have h : ∃ n, ∃ v, s u + i m = s v + i n := ⟨m,u,rfl⟩
    unfold coord
    rw [dif_pos h]
    obtain ⟨v,hv⟩ := h.choose_spec
    have he := congrArg f hv
    rw [map_add,map_add,hs,hs,hi,hi,add_zero,add_zero] at he
    have huv := hb he
    subst v
    rw [← inj (add_left_cancel hv)]
  have out (x) (h : ¬ ∃ u, f x = b u) : coord x = 0 := by
    unfold coord
    rw [dif_neg]
    rintro ⟨m,u,rfl⟩
    exact h ⟨u,by rw [map_add,hi,add_zero,hs]⟩
  refine ⟨coord,?_,val,out,?_⟩
  · intro x t
    by_cases h : ∃ u, f x = b u
    · obtain ⟨u,hu⟩ := h
      obtain ⟨m,rfl⟩ := dec x u hu
      rw [add_assoc,← map_add,val,val,mul_assoc]
      rfl
    · rw [out x h,zero_mul]
      apply out
      rwa [map_add,hi,add_zero]
  · intro x u h
    obtain ⟨m,rfl⟩ := dec x u h
    exact ⟨m,rfl,val u m⟩

end Q484.Height
