import Q484.HeightFull.PointBiextension
open scoped NumberField
namespace Q484.Height

namespace PointBiextension
variable {A L : Type} [AddCommGroup A] [Field L]
  (D : PointBiextension A L) (N : ℕ)

theorem pointRatios (div : Function.Surjective (fun m : Additive Lˣ => N • m))
    (rigid : ∀ h z, D.trivial (D.sum 0 0 0 h z) =
      D.trivial z.val.1 + D.trivial z.val.2) :
    ∃ e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)),
      ∀ t a : killedBy N A, ∃ (x : D.H t.val) (m : Additive Lˣ),
        D.π t.val x = a.val ∧ N • x = D.j t.val m ∧
        D.toricPower N t x - m = (e a t).val := by
  have lifts (t a : killedBy N A) : ∃ x : D.H t.val, D.π t.val x = a.val ∧ N • x = 0 := by
    obtain ⟨x,hx⟩ := D.surj t.val a.val
    obtain ⟨m,hm⟩ := (D.ker t.val (N • x)).mp (by
      rw [map_nsmul, hx]
      exact a.property)
    obtain ⟨z,hz⟩ := div m
    change N • z = m at hz
    refine ⟨x - D.j t.val z, ?_, ?_⟩
    · rw [map_sub, hx, (D.ker _ _).mpr ⟨z,rfl⟩, sub_zero]
    · rw [smul_sub, ← map_nsmul, hz, hm, sub_self]
  choose x hx nx using lifts
  let w (a t : killedBy N A) : killedBy N (Additive Lˣ) :=
    ⟨D.toricPower N t (x t a), by
      change N • D.toricPower N t (x t a) = 0
      rw [← map_nsmul, nx, map_zero]⟩
  have ratio (t a : killedBy N A) : ∃ (y : D.H t.val) (m : Additive Lˣ),
      D.π t.val y = a.val ∧ N • y = D.j t.val m ∧
      D.toricPower N t y - m = (w a t).val :=
    ⟨x t a, 0, hx t a, by rw [nx, map_zero], sub_zero _⟩
  have addLeft (a b t : killedBy N A) : w (a+b) t = w a t + w b t := by
    apply Subtype.ext
    rw [← D.weil_on_torsion N t (a+b) _ (ratio t (a+b)) (x t a + x t b)
      (by rw [map_add, hx, hx]; rfl) (by rw [smul_add, nx, nx, add_zero]), map_add]
    rfl
  have addRight (a t u : killedBy N A) : w a (t+u) = w a t + w a u := by
    let z : baerFibre (D.π t.val) (D.π u.val) :=
      ⟨(x t a, x u a), (hx t a).trans (hx u a).symm⟩
    have nz : N • z = 0 := Subtype.ext (Prod.ext (nx t a) (nx u a))
    apply Subtype.ext
    rw [← D.weil_on_torsion N (t+u) a _ (ratio (t+u) a)
      (D.sum t.val u.val (t+u).val rfl z)
      ((D.first _ _ _ _ z).trans (hx t a)) (by rw [← map_nsmul, nz, map_zero])]
    change D.trivial (D.power N (t+u).val 0 (t+u).property (D.sum _ _ _ _ z)) = _
    rw [D.distributive N t.val u.val (t+u).val 0 0 0 rfl (zero_add 0)
      t.property u.property (t+u).property z, rigid]
    rfl
  exact ⟨AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (w a) (addRight a))
    (fun a b => AddMonoidHom.ext (addLeft a b)), ratio⟩

end PointBiextension

end Q484.Height
