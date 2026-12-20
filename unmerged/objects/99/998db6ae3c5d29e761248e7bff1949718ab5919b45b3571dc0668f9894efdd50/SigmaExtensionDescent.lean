import Q484.HeightFull.SigmaExtensionOpen
namespace Q484.Height.SigmaExtension
variable {A L G : Type} [AddCommGroup A] [Field L] [Algebra L ℂ] [AddCommGroup G]
    (E : SigmaExtension A L) (b : A) (inc : Additive Lˣ →+ G)
    (p : G →+ A) (ker : p.ker = inc.range)

noncomputable def unitComplex (m : Additive Lˣ) : ℂ := algebraMap L ℂ (m.toMul : L)

theorem unitComplex_injective : Function.Injective (unitComplex (L := L)) :=
  fun _ _ h => Additive.toMul.injective (Units.ext ((algebraMap L ℂ).injective h))

theorem unitComplex_add (m n : Additive Lˣ) :
    unitComplex (m+n) = unitComplex m * unitComplex n :=
  map_mul (algebraMap L ℂ) (m.toMul : L) (n.toMul : L)

theorem unitComplex_ne_zero (m : Additive Lˣ) : unitComplex m ≠ 0 :=
  map_ne_zero (algebraMap L ℂ) m.toMul.ne_zero

include ker in
theorem line_descent [Infinite A] (rC : G → ℂ)
    (unitC : ∀ m, rC (inc m) = algebraMap L ℂ (m.toMul : L))
    (lawC : ∀ y z, rC (y+z) = rC y * rC z * algebraMap L ℂ ((E.μ (p y) (p z) b).toMul : L))
    (bad : Set A) (finite : bad.Finite)
    (chart : ∀ a ∉ bad, ∃ z, p z = a ∧ rC z = 1) :
    ∃ r : G → Additive Lˣ, (∀ y, algebraMap L ℂ ((r y).toMul : L) = rC y) ∧
      (∀ m, r (inc m) = m) ∧ ∀ y z, r (y+z) = r y + r z + E.μ (p y) (p z) b := by
  have values (x : G) : ∃ m : Additive Lˣ, unitComplex m = rC x := by
    have hf : (bad ∪ ((fun a => p x + a) ⁻¹' bad)).Finite :=
      finite.union (finite.preimage (add_right_injective (p x)).injOn)
    obtain ⟨a,ha⟩ := hf.exists_notMem
    obtain ⟨y,hy,ey⟩ := chart a (fun h => ha (Or.inl h))
    obtain ⟨z,hz,ez⟩ := chart (p x+a) (fun h => ha (Or.inr h))
    have h : x+y-z ∈ p.ker := by
      change p (x+y-z) = 0
      rw [map_sub,map_add,hy,hz,sub_self]
    rw [ker] at h
    obtain ⟨m,hm⟩ := h
    have e : x+y = z + inc m := by rw [hm,add_sub_cancel]
    refine ⟨m - E.μ (p x) (p y) b, ?_⟩
    apply mul_right_cancel₀ (unitComplex_ne_zero (E.μ (p x) (p y) b))
    rw [← unitComplex_add,sub_add_cancel]
    have t := congrArg rC e
    rw [lawC,lawC,ey,ez,mul_one,one_mul,projection_inc inc p ker,E.zero_right,unitC] at t
    change rC x * unitComplex (E.μ (p x) (p y) b) = unitComplex m * algebraMap L ℂ 1 at t
    rw [map_one,mul_one] at t
    exact t.symm
  choose r hr using values
  refine ⟨r, hr, ?_, ?_⟩
  · intro m
    apply unitComplex_injective
    rw [hr,unitC]
    rfl
  · intro y z
    apply unitComplex_injective
    rw [unitComplex_add,unitComplex_add,hr,hr,hr,lawC]
    rfl

end Q484.Height.SigmaExtension
