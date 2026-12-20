import Q484.Local.HyperplaneChart
open CategoryTheory AlgebraicGeometry Q484.Local Q484.Projection.ProjectiveChart
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false

theorem vectorOpenRatio {I K : Type} [Field K] {X : Scheme.{0}} (e : X ⟶ space I K)
    (i j : I) :
    let O := e ⁻¹ᵁ U K i
    O.ι ⁻¹ᵁ (e ⁻¹ᵁ U K j) = O.toScheme.basicOpen (-O.topIso.inv (hyperplaneEq e i j)) := by
  intro O
  have hv : O.topIso.inv = O.ι.appLE O ⊤ O.ι_preimage_self.ge := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  have neg (x : Γ(O.toScheme,⊤)) : O.toScheme.basicOpen (-x) = O.toScheme.basicOpen x := by
    have h := congrArg (fun y : Γ(O.toScheme,⊤) => O.toScheme.basicOpen y) (neg_mul_neg x x)
    simpa only [Scheme.basicOpen_mul,inf_idem] using h
  rw [neg,hv,Scheme.basicOpen_appLE,top_inf_eq,hyperplane_basicOpen]
  ext x
  exact (and_iff_right x.property).symm

#print axioms vectorOpenRatio
end Q484.HeightFull

