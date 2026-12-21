import Q484.HeightFull.PicIdealGeneric
import Q484.HeightFull.PicIdealInfinity
import Q484.HeightFull.PicIdealSecant

namespace Q484.HeightFull
open IsLocalRing
variable {S L : Type*} [CommRing S] [IsDomain S] [Field L]
    (φ : S →+* L) (z : Lˣ) (P : Ideal S) [P.IsPrime]
    (ρ : Localization.AtPrime P →+* L) (inj : Function.Injective ρ)
    (base : ∀ a, ρ (algebraMap S (Localization.AtPrime P) a) = φ a)
local notation "Rₚ" => Localization.AtPrime P

/- In a local trivialization the multiplication coefficient is the inverse
of the corrected secant ratio, times the unit of the remaining frame. -/
include inj base in
theorem picIdealGermRatio (κ : Rₚˣ) (n d : Rₚ) (hd : d ≠ 0)
    (fraction : z.val * ρ n = ρ κ.val * ρ d)
    (ratio : ∃ c : Rₚ, IsUnit c ∧ n = d*c) : PicIdealGerm φ z P := by
  obtain ⟨c,⟨e,he⟩,eq⟩ := ratio
  rw [eq,← he,map_mul] at fraction
  have h : z.val * ρ e.val = ρ κ.val := by
    apply mul_right_cancel₀ (show ρ d ≠ 0 from fun q => hd (inj (q.trans (map_zero ρ).symm)))
    rw [mul_assoc,mul_comm (ρ e.val),fraction]
  refine ⟨ρ,base,κ*e⁻¹,?_⟩
  change ρ (κ.val*(e⁻¹).val) = z.val
  have hi : e.val * (e⁻¹).val = 1 := e.val_inv
  rw [map_mul,← h,mul_assoc,← map_mul,hi,map_one,mul_one]

include inj base in
theorem picIdealGermAffine (κ : Rₚˣ) (x y u v t m a b f g : Rₚ)
    (point : y^2 = x^3+a*x+b) (marked : v^2 = u^3+a*u+b)
    (secant : 2*y*m+(t-x)*m^2 = x^2+x*t+t^2+a)
    (generic : IsUnit (t-u))
    (source : Ideal.span ({x-u,y+v} : Set Rₚ) = Ideal.span ({f} : Set Rₚ))
    (target : Ideal.span ({m^2-x-t-u,-y-m*(m^2-x-t-x)+v} : Set Rₚ) =
      Ideal.span ({g} : Set Rₚ))
    (nonzero : (m^2-x-t-u)*f ≠ 0)
    (fraction : z.val * ρ ((y+v-m*(x-u))*g) = ρ κ.val * ρ ((m^2-x-t-u)*f)) :
    PicIdealGerm φ z P :=
  picIdealGermRatio φ z P ρ inj base κ _ _ nonzero fraction
    (picIdealSecant x y u v t m a b f g point marked secant generic source target nonzero)

include inj base in
theorem picIdealGermInfinity (κ : Rₚˣ) (s q a b t h u v X : Rₚ)
    (cubic : q = (-s)^3 + a*(-s)*q^2 + b*q^3)
    (hs : residue Rₚ s = 0) (hq : residue Rₚ q = 0)
    (generic : residue Rₚ u ≠ residue Rₚ t) (special : residue Rₚ X = residue Rₚ t)
    (param : s ≠ 0)
    (fraction :
      z.val * ρ (s*(-(v+h)*(-s-t*q)-(u-t)*(1-h*q))) = ρ κ.val * ρ ((-s-t*q)*(u-X)) ∨
      z.val * ρ (q*(-(v+h)*(-s-t*q)-(u-t)*(-1-h*q))) = ρ κ.val * ρ (s*(-s-t*q)*(u*q+s))) :
    PicIdealGerm φ z P := by
  obtain ⟨_,hl,hx,hk,⟨c,hc,_,ec⟩,⟨d,hd,_,ed⟩⟩ :=
    picIdealInfinity s q a b t h u v X cubic hs hq generic special param
  rcases fraction with h₁|h₂
  · exact picIdealGermRatio φ z P ρ inj base κ _ _ (mul_ne_zero hl hx) h₁ ⟨c,hc,ec.symm⟩
  · exact picIdealGermRatio φ z P ρ inj base κ _ _
      (mul_ne_zero (mul_ne_zero param hl) hk) h₂ ⟨d,hd,ed.symm⟩

#print axioms picIdealGermAffine
#print axioms picIdealGermInfinity
end Q484.HeightFull
