import Q484.HeightFull.RankFineCompletion
namespace Q484.Height
variable {p : ℕ} [Fact p.Prime] {I T Y : Type} [Fintype I] [DecidableEq I]
  [AddCommGroup T] [Module ℤ_[p] T] [AddCommGroup Y] [Module ℤ_[p] Y]

/-- Algebraic polarization after the SW quadratic and bracket identities.
Division by two takes place in the characteristic-zero field, including at p=2. -/
theorem n20_sw_polarization
    (φ : ((Option I → ℤ_[p]) × T) →ₗ[ℤ_[p]] Y)
    (log : Y →ₗ[ℤ_[p]] ℚ_[p])
    (B : LinearMap.BilinForm ℚ_[p] (Option I → ℚ_[p]))
    (a b bracket : ℚ_[p]) (hb : b ≠ 0) (hbr : bracket = b)
    (hη hν : (Option I → ℚ_[p]) → ℚ_[p]) :
    let f : (Option I → ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p] :=
      ∑ i, log (φ (Pi.single i 1,0)) • LinearMap.proj i
    let J := rankFineMap p (Option I) T
    (∀ x, hν x = a * (f x)^2 + b * hη x) →
    (∀ x y, B x y = (hη (x+y) - hη x - hη y) / 2) →
    Submodule.span ℚ_[p] (Set.range fun z : LinearMap.ker φ => J z.val) = LinearMap.ker f →
    let normalized := fun x y => (hν (x+y) - hν x - hν y) / 2 / bracket
    (∀ x y, normalized x y = B x y + (a / b) * f x * f y) ∧
    (∀ x : LinearMap.ker φ, ∀ y, normalized (J x.val) y = B (J x.val) y) ∧
    ∀ x y : LinearMap.ker φ, normalized (J x.val) (J y.val) = B (J x.val) (J y.val) := by
  intro f J quad pol spanEq normalized
  have formula (x y : Option I → ℚ_[p]) :
      normalized x y = B x y + (a / b) * f x * f y := by
    unfold normalized
    rw [hbr, quad, quad, quad, pol, map_add]
    field_simp
    <;> ring
  have restrict (x : LinearMap.ker φ) (y : Option I → ℚ_[p]) :
      normalized (J x.val) y = B (J x.val) y := by
    have hx : J x.val ∈ LinearMap.ker f := by
      rw [← spanEq]
      exact Submodule.subset_span ⟨x,rfl⟩
    rw [formula, LinearMap.mem_ker.mp hx, mul_zero, zero_mul, add_zero]
  exact ⟨formula, restrict, fun x y => restrict x (J y.val)⟩
#print axioms n20_sw_polarization
end Q484.Height
