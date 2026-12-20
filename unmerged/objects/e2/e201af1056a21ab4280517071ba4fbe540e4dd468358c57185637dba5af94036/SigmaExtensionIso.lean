import Q484.HeightFull.SigmaExtensionTransport

namespace Q484.Height.SigmaExtension
variable {A L G : Type} [AddCommGroup A] [Field L] [AddCommGroup G]
  (E : SigmaExtension A L) (b : A) (inc : Additive Lˣ →+ G) (p : G →+ A)
  (r : G → Additive Lˣ) (surj : Function.Surjective p) (ker : p.ker = inc.range)
  (unit : ∀ m, r (inc m) = m)
  (law : ∀ y z, r (y+z) = r y + r z + E.μ (p y) (p z) b)

def readPoint : G →+ E.Point b :=
  AddMonoidHom.mk' (fun y => ⟨p y, r y⟩)
    (fun y z => Point.ext (map_add p y z) (law y z))

include ker in
theorem projection_inc (m : Additive Lˣ) : p (inc m) = 0 := by
  change inc m ∈ p.ker
  rw [ker]
  exact ⟨m,rfl⟩

include surj ker unit in
theorem readPoint_bijective : Function.Bijective (E.readPoint b p r law) := by
  constructor
  · intro x y h
    have hxy : x-y ∈ p.ker := by
      change p (x-y) = 0
      rw [map_sub,sub_eq_zero]
      exact congrArg Point.base h
    rw [ker] at hxy
    obtain ⟨m,hm⟩ := hxy
    have hr : r (x-y) = 0 := by
      have e := map_sub (E.readPoint b p r law) x y
      rw [h, sub_self] at e
      exact congrArg Point.value e
    rw [← hm,unit] at hr
    rw [hr,map_zero] at hm
    exact sub_eq_zero.mp hm.symm
  · intro x
    obtain ⟨y,hy⟩ := surj x.base
    refine ⟨y + inc (x.value - r y), Point.ext ?_ ?_⟩
    · change p (y + inc _) = x.base
      rw [map_add, projection_inc inc p ker, add_zero,hy]
    · change r (y + inc _) = x.value
      rw [law, unit, projection_inc inc p ker, E.zero_right, add_zero]
      abel

noncomputable def iso : E.Point b ≃+ G :=
  (AddEquiv.ofBijective (E.readPoint b p r law)
    (E.readPoint_bijective b inc p r surj ker unit law)).symm

local notation "ι" => E.iso b inc p r surj ker unit law

theorem iso_project (x : E.Point b) : p (ι x) = x.base :=
  congrArg Point.base ((ι).symm_apply_apply x)

theorem iso_value (x : E.Point b) : r (ι x) = x.value :=
  congrArg Point.value ((ι).symm_apply_apply x)

theorem iso_unit (m : Additive Lˣ) : ι (E.model.j b m) = inc m := by
  apply (ι).symm.injective
  refine ((ι).symm_apply_apply _).trans ?_
  exact Point.ext (projection_inc inc p ker m).symm (unit m).symm

theorem iso_nat (Γ : Type) [Group Γ] [DistribMulAction Γ A]
    [DistribMulAction Γ (Additive Lˣ)] [SMul Γ G]
    (equiv : ∀ (g : Γ) a b c, E.μ (g • a) (g • b) (g • c) = g • E.μ a b c)
    (hp : ∀ (g : Γ) x, p (g • x) = g • p x)
    (hr : ∀ (g : Γ) x, r (g • x) = g • r x)
    (n : ℕ) (g : Γ) (a : A) (h : n • a = b) (h' : n • (g • a) = b)
    (y : E.model.H a) :
    ι (E.model.power n _ _ h' ((E.transport Γ equiv).act g a y)) =
      g • ι (E.model.power n _ _ h y) := by
  apply (ι).symm.injective
  refine ((ι).symm_apply_apply _).trans ?_
  let z : E.Point a := y
  let w : E.Point b := E.model.power n a b h y
  apply Point.ext
  · change g • z.base = p (g • ι w)
    rw [hp,E.iso_project]
    rfl
  · change n • (g • z.value) + E.correction n (g • a) (g • z.base) =
      r (g • ι w)
    rw [hr,E.iso_value b inc p r surj ker unit law w,smul_comm n g,E.correction_action Γ equiv,← smul_add]
    rfl

end Q484.Height.SigmaExtension
