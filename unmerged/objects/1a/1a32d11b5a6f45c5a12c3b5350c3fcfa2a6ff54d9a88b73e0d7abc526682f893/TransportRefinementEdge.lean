import Q484.CrystalFull.TransportSubEdge
import Q484.CrystalFull.TransportSubSingle

namespace Q484.Crystal
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 2600000

theorem transport_single_edge (R S : Subalgebra k K)
    (a b : S) (na : a ≠ 0) (nb : b ≠ 0)
    (hab : IsCoprime a b) (ea : R ⊔ S = transportOpen S (a:K)) (w : transportSubH1 R S) :
    transportSubEdge R (transportOpen S (b:K)) (transportSubSingle R S a b na nb hab ea w) =
      transportSubEdge R S w := by
  let T := R ⊔ S
  letI := transportAlg (show R ≤ T from le_sup_left)
  letI := transportAlg (show S ≤ T from le_sup_right)
  letI := transportBaseTower (show R ≤ T from le_sup_left)
  letI := transportBaseTower (show S ≤ T from le_sup_right)
  simp only [transportSubEdge,transportSubSingle,transportEdge,LinearEquiv.trans_apply,
    LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  generalize curveCechForms k R S T w = v
  induction v using Submodule.Quotient.induction_on with
  | _ z => rfl

theorem transport_double_edge (R S : Subalgebra k K)
    (a b : S) (c d : R) (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) (nd : d ≠ 0)
    (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (ea : R ⊔ S = transportOpen S (a:K))
    (ec : R ⊔ transportOpen S (b:K) = transportOpen R (c:K)) (w : transportSubH1 R S) :
    transportSubEdge (transportOpen R (d:K)) (transportOpen S (b:K))
      (transportSubRefine R S a b c d na nb nc nd hab hcd ea ec w) = transportSubEdge R S w := by
  let T := R ⊔ S
  let U := transportOpen R (d:K)
  letI := transportAlg (show R ≤ T from le_sup_left)
  letI := transportAlg (show S ≤ T from le_sup_right)
  letI := transportBaseTower (show R ≤ T from le_sup_left)
  letI := transportBaseTower (show S ≤ T from le_sup_right)
  simp only [transportSubEdge,transportSubRefine,transportDoubleRefine,transportEdge,
    LinearEquiv.trans_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  generalize curveCechForms k R S T w = v
  induction v using Submodule.Quotient.induction_on with
  | _ z =>
    let i : R →ₐ[k] U := Subalgebra.inclusion le_sup_left
    have e : U.val.comp i = R.val := rfl
    change transportModPull U.val (transportModPull i (transportLeft k R S T
      (Submodule.Quotient.mk z))) = transportModPull R.val _
    rw [transport_mod_comp,e]

end Q484.Crystal
