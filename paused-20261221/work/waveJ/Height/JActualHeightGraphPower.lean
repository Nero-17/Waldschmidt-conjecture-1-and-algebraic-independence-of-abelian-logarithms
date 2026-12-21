import Q484.CrystalFull.LiftReduction
namespace Q484.CrystalFull
open Filter Q484.Crystal MvPolynomial
set_option maxHeartbeats 3800000

theorem actualGraphPower {R K k : Type*} [CommRing R] [Field K] [Field k]
    [DecidableEq K] [DecidableEq k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : R →+* K) (inj : Function.Injective f) (red : R →+* k)
    (locality : ∀ t, red t ≠ 0 → IsUnit t)
    (E : WeierstrassCurve K) (D : WeierstrassCurve k)
    [E.toAffine.IsElliptic] [D.toAffine.IsElliptic] [Infinite D.toAffine.Point]
    (r : E.toAffine.Point →+ D.toAffine.Point) (surj : Function.Surjective r)
    (chart : affineReduction f red E.toAffine D.toAffine r)
    (a : AddMonoid.End E.toAffine.Point) (b : AddMonoid.End D.toAffine.Point)
    (T : Bool × Bool → MvPolynomial Bool R)
    (ga : represents E (MvPolynomial.map f ∘ T) a)
    (gb : represents D (MvPolynomial.map red ∘ T) b)
    (powers : ∀ᶠ z in cofinite, ∀ j : Bool,
      eval (affineCoords D.toAffine z) (MvPolynomial.map red (T (false,j))) =
      (affineCoords D.toAffine z j)^p *
        eval (affineCoords D.toAffine z) (MvPolynomial.map red (T (true,j)))) :
    (∀ z, r (a z) = b (r z)) ∧
    represents D (fun t => if t.1 then 1 else (X t.2)^p) b := by
  refine ⟨reduction_from_graphs f inj red locality E D r surj chart a b T ga gb,?_⟩
  unfold represents at gb ⊢
  filter_upwards [gb,powers] with z hz hp
  refine ⟨hz.1,?_,hz.2.2.1,?_⟩
  · intro j
    simp
  · intro j
    rw [hz.2.2.2 j]
    change eval (affineCoords D.toAffine z) (MvPolynomial.map red (T (false,j))) /
      eval (affineCoords D.toAffine z) (MvPolynomial.map red (T (true,j))) = _
    have ne : eval (affineCoords D.toAffine z) (MvPolynomial.map red (T (true,j))) ≠ 0 :=
      hz.2.1 j
    rw [hp j,mul_div_cancel_right₀ _ ne]
    simp
end Q484.CrystalFull
