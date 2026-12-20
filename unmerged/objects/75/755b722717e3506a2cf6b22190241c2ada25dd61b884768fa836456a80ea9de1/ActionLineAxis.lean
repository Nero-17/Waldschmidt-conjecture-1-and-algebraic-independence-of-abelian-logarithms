import Q484.HeightFull.ActionCartierLine

namespace Q484.HeightFull

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]

theorem actionLineRight (origin : V ≃ₗ[ℂ] ℂ) (frame : W ≃ₗ[ℂ] ℂ)
    (e : V) (rigid : origin e = 1) (mul : W →ₗ[ℂ] V →ₗ[ℂ] W)
    (unit : ∀ w, mul w e = w) (w : W) (z : V) :
    frame (mul w z) = frame w * origin z := by
  have hz : origin z • e = z := by
    apply origin.injective
    rw [map_smul, rigid, smul_eq_mul, mul_one]
  calc
    frame (mul w z) = frame (mul w (origin z • e)) := by rw [hz]
    _ = frame w * origin z := by rw [map_smul, unit, map_smul, smul_eq_mul, mul_comm]

theorem actionLineAxis {G : Type*} (coord : G → ℂ) (inc : ℂˣ → G)
    (origin : V ≃ₗ[ℂ] ℂ) (e : V) (rigid : origin e = 1)
    (point : ℂˣ → V) (scale : ∀ l : ℂˣ, point l = (l : ℂ) • e)
    (eval : ∀ l, coord (inc l) = origin (point l)) :
    ∀ l : ℂˣ, coord (inc l) = l := by
  intro l
  rw [eval, scale, map_smul, rigid, smul_eq_mul, mul_one]

theorem actionLineLinear {G E : Type*} [Add G] [Zero E] (p : G → E)
    (coord : G → ℂ) (origin : V ≃ₗ[ℂ] ℂ) (e : V) (rigid : origin e = 1)
    (point : ∀ z, p z = 0 → V)
    (eval : ∀ z h, coord z = origin (point z h))
    (y : G) (frame : W ≃ₗ[ℂ] ℂ) (w : W)
    (mul : W →ₗ[ℂ] V →ₗ[ℂ] W) (unit : ∀ x, mul x e = x)
    (prod : ∀ z h, coord (y + z) = frame (mul w (point z h))) :
    ∃ c : ℂ, ∀ z, p z = 0 → coord (y + z) = c * coord z := by
  refine ⟨frame w, fun z h => ?_⟩
  rw [prod z h, eval z h, actionLineRight origin frame e rigid mul unit]

#print axioms actionLineRight
#print axioms actionLineAxis
#print axioms actionLineLinear
end Q484.HeightFull
