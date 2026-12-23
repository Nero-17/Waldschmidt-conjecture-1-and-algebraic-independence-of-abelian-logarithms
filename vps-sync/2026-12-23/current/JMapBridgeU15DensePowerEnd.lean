import Q484Recovery053

namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial Filter
set_option maxHeartbeats 4800000

/- Conditional bridge for Q484Recovery047 at the special endomorphism
identification before U15prime. Replace T, graph, cross and compat by the
same graph and reduction data from Recovery050. Instantiate red and r by
the residue map and point reduction there, and coords by the Point.some
formula for the specified p-power map σ on the reference special fibre. -/
theorem u15DensePowerEnd {B k G : Type*} [CommRing B] [Field k] [DecidableEq k]
    [AddCommGroup G] (U : WeierstrassCurve k) [U.IsElliptic] [Infinite U.toAffine.Point]
    (T : Bool × Bool → MvPolynomial Bool B) (red : B →+* k)
    (b σ : AddMonoid.End U.toAffine.Point) (p : ℕ) [Fact p.Prime] [CharP k p]
    (graph : represents U (MvPolynomial.map red ∘ T) b)
    (cross : ∀ᶠ z in cofinite, ∀ j : Bool,
      eval (affineCoords U.toAffine z) (MvPolynomial.map red (T (false,j))) =
        (affineCoords U.toAffine z j)^p *
        eval (affineCoords U.toAffine z) (MvPolynomial.map red (T (true,j))))
    (r : G →+ U.toAffine.Point) (a : AddMonoid.End G)
    (compat : ∀ z, r (a z) = b (r z))
    (coords : ∀ x y (h : U.toAffine.Nonsingular x y),
      ∃ h' : U.toAffine.Nonsingular (x^p) (y^p),
        σ (.some (x := x) (y := y) h) = .some (x := x^p) (y := y^p) h') :
    b = σ ∧ (∀ z, r (a z) = σ (r z)) ∧ r.comp a = σ.comp r ∧
    represents U (MvPolynomial.map red ∘ T) σ ∧
    represents U (fun t => if t.1 then 1 else (X t.2)^p) b := by
  have power := recovery053Graph U σ p (recovery056Coordinates U σ p coords).2
  have dense : ∀ᶠ z in cofinite, b z = σ z := by
    unfold represents at graph power
    filter_upwards [graph,power,cross] with z hb hs hcross
    apply affineCoords_inj U.toAffine hb.2.2.1 hs.2.2.1
    funext j
    have hσ : affineCoords U.toAffine (σ z) j = (affineCoords U.toAffine z j)^p := by
      simpa using hs.2.2.2 j
    rw [hb.2.2.2 j, hσ]
    exact (div_eq_iff (hb.2.1 j)).mpr (hcross j)
  have eq : b = σ := by
    apply AddMonoidHom.ext
    intro x
    have inj : Function.Injective (fun y : U.toAffine.Point => x + y) :=
      fun _ _ h => add_left_cancel h
    have shift : ∀ᶠ y in cofinite, b (x+y) = σ (x+y) :=
      inj.tendsto_cofinite.eventually dense
    obtain ⟨y,hy,hxy⟩ := (dense.and shift).exists
    rw [map_add,map_add,hy] at hxy
    exact add_right_cancel hxy
  subst b
  exact ⟨rfl,compat,AddMonoidHom.ext compat,graph,power⟩

#print axioms u15DensePowerEnd
end Q484.CrystalFull
