import Q484.Local.HyperplaneOverlap

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Local Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] {X : Scheme.{0}}

theorem vectorTopRestrict {U V : X.Opens} (h : V ≤ U) (r : Γ(X,U)) :
    (X.homOfLE h).appTop (U.topIso.inv r) =
      V.topIso.inv (X.presheaf.map (homOfLE h).op r) := by
  have e : U.topIso.inv ≫ (X.homOfLE h).appTop =
      X.presheaf.map (homOfLE h).op ≫ V.topIso.inv := by
    rw [Scheme.homOfLE_appTop, Scheme.Opens.topIso_inv, Scheme.Opens.topIso_inv,
      ← Functor.map_comp, ← Functor.map_comp]
    congr 1
  exact ConcreteCategory.congr_hom e r

theorem vectorOpenTransition (e : X ⟶ space (Fin 3) K) (V : X.Opens)
    (hv : V ≤ e ⁻¹ᵁ U K 1) :
    let O := e ⁻¹ᵁ U K 1
    let Z := e ⁻¹ᵁ U K 2
    let s := -O.topIso.inv (hyperplaneEq e 1 0)
    let w := -O.topIso.inv (hyperplaneEq e 1 2)
    let x := Z.topIso.inv (hyperplaneEq e 2 0)
    let y := -Z.topIso.inv (hyperplaneEq e 2 1)
    let a := X.homOfLE (inf_le_left (a := Z) (b := V))
    let b := X.homOfLE (inf_le_right (a := Z) (b := V))
    let r := X.homOfLE hv
    a.appTop x * b.appTop (r.appTop w) = b.appTop (r.appTop s) ∧
    a.appTop y * b.appTop (r.appTop w) = 1 := by
  intro O Z s w x y a b r
  have eq : b ≫ r = X.homOfLE (inf_le_right.trans hv : Z ⊓ V ≤ O) := by
    apply (cancel_mono O.ι).mp
    unfold b r
    rw [Category.assoc,Scheme.homOfLE_ι,Scheme.homOfLE_ι,Scheme.homOfLE_ι]
  have hr (v : Γ(O.toScheme,⊤)) : b.appTop (r.appTop v) =
      (X.homOfLE (inf_le_right.trans hv : Z ⊓ V ≤ O)).appTop v := by
    change (b ≫ r).appTop v = _
    rw [eq]
  rw [hr,hr]
  unfold a s w x y
  simp only [map_neg,vectorTopRestrict,neg_mul_neg]
  have h0 := hyperplaneTransition e 1 2 0 (inf_le_right.trans hv : Z ⊓ V ≤ O) inf_le_left
  have h1 := hyperplaneTransition e 1 2 1 (inf_le_right.trans hv : Z ⊓ V ≤ O) inf_le_left
  have diag : hyperplaneEq e 1 1 = 1 := by
    unfold hyperplaneEq
    rw [ratio_diag,map_one,map_one]
  rw [diag,map_one] at h1
  constructor
  · rw [mul_neg,← map_mul,mul_comm,← h0]
  · rw [← map_mul,mul_comm,← h1,map_one]

#print axioms vectorOpenTransition
end Q484.HeightFull


