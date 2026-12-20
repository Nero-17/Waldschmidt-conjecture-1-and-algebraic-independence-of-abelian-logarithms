import Q484.HeightFull.SigmaCocycle
namespace Q484.Height.PoincareCover
noncomputable section
variable {S : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ} {C : Type} [AddCommGroup C]
  (h : SigmaPeriods S Λ η) (u : ℂ →+ C)
  (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
structure Lift where
  z : ℂ
  w : ℂ
  t : ℂ
  nz : t ≠ 0

def coeff (S : ℂ → ℂ) (x : Lift) := x.t / sigmaInverse S x.z x.w

def fibre (S : ℂ → ℂ) (u : ℂ →+ C) : Setoid Lift :=
  Setoid.ker (fun x => (u x.z,u x.w,coeff S x))

include h in
theorem inv_ne (z w : ℂ) : sigmaInverse S z w ≠ 0 :=
  div_ne_zero (mul_ne_zero (h.nz _) (h.nz _)) (h.nz _)

include h exactness in
theorem orbit (x y : Lift) : (fibre S u).r x y ↔
    ∃ a b, y.z = x.z + Λ a ∧ y.w = x.w + Λ b ∧
      y.t = x.t * Complex.exp (-(η a*x.w)) * Complex.exp (-(η b*y.z)) := by
  change (u x.z,u x.w,coeff S x) = (u y.z,u y.w,coeff S y) ↔ _
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hz,hw,ht⟩
    obtain ⟨a,ha⟩ := (exactness (y.z-x.z)).mp (by rw [map_sub,hz,sub_self])
    obtain ⟨b,hb⟩ := (exactness (y.w-x.w)).mp (by rw [map_sub,hw,sub_self])
    have az : y.z = x.z + Λ a := by rw [ha,add_sub_cancel]
    have bw : y.w = x.w + Λ b := by rw [hb,add_sub_cancel]
    refine ⟨a,b,az,bw,?_⟩
    have e := (div_eq_iff (inv_ne h y.z y.w)).mp ht.symm
    rw [e,bw,h.right,az,h.left,coeff,← mul_assoc,← mul_assoc,
      div_mul_cancel₀ _ (inv_ne h _ _)]
  · rintro ⟨a,b,az,bw,ht⟩
    have ha := (exactness (Λ a)).mpr ⟨a,rfl⟩
    have hb := (exactness (Λ b)).mpr ⟨b,rfl⟩
    rw [coeff,coeff,ht,bw,h.right,az,h.left,map_add,map_add,ha,hb,add_zero,add_zero,
      mul_div_mul_right _ _ (Complex.exp_ne_zero _),mul_div_mul_right _ _ (Complex.exp_ne_zero _)]
    exact ⟨rfl,rfl,rfl⟩

include h in
def sectionLift (z w : ℂ) : Lift := ⟨z,w,sigmaInverse S z w,inv_ne h z w⟩

include h in
theorem section_normalized (z w : ℂ) : coeff S (sectionLift h z w) = 1 :=
  div_self (inv_ne h z w)

#print axioms orbit
#print axioms section_normalized
end
end Q484.Height.PoincareCover
